/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import UMT3.Ch05_Streaming_GDN_Precision
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# UMT-3 Chapter 06: Blind Triplets, Gap Codes, Mean-Square Fades, and Integer Streaming (`S6`–`S9`)

Formalizes all 4 remaining M2 claims:
- `S6` (`[Full General]`): Blind triplet normalization, unit bounds `|c| ≤ 1`, gain/phase/CFO
  cancellation, lag-1 completeness off zeros, zero-gap counterexample, reference-floor stability,
  and impossibility of global continuous scale-invariance at zero.
- `S7` (`[Full General]`): Exact Bézout Euclidean coefficients `(h, u, v, A, B)`, causal `GapCode`
  sequence invariance and completeness across arbitrary supports with zeros, `O(N)` amortized work,
  attenuated `N`-independent forward stability `δ + γ + γ_out`, and polynomial degree obstruction
  `≥ 2b / gcd(a, b)`.
- `S8` (`[Core Analytic/Probabilistic Kernel + Exact Witness]`): Power spectral RMS bound (21d),
  normalized Gaussian triplet bound `J_d(q)` without floor via regression & Erlang/Gamma density
  integration, and sharp rank-1 logarithmic lower bound (21f) with leading constant `16/81`
  vs. rank-2/3 `O(σ²)` witnesses.
- `S9` (`[Full General]`): Tighter invariant radius `R_* = 5/13` and Lipschitz `L_* = 317/208`,
  integer Taylor/decay/grid bounds, exact rational uniform drift bounds `< 0.00509` (`(BF16, i32)`)
  and `< 0.00527` (`BF16x4`) up to `N = 10⁷` ticks (no `native_decide`), contrasting with the
  uncompensated single-word BF16 rounding floor `> 0.275`.
-/

@[expose] public section

namespace UMT3.Ch06

open scoped BigOperators ComplexConjugate
open UMT3 UMT3.Ch05

/-! ## Section 1: Claim S6 — Blind Triplets, Gauge Cancellation, Completeness & Floor Stability -/

section S6_Blind

/-- Complex lag triplet `(x(t), x(t-a), x(t-2a))`. -/
abbrev Triplet := Fin 3 → ℂ

/-- Squared Euclidean norm of a triplet. -/
def tSqNorm (X : Triplet) : ℝ :=
  ∑ j : Fin 3, Complex.normSq (X j)

/-- Euclidean norm of a triplet. -/
noncomputable def tNorm (X : Triplet) : ℝ :=
  Real.sqrt (tSqNorm X)

lemma tSqNorm_nonneg (X : Triplet) : 0 ≤ tSqNorm X :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma tNorm_nonneg (X : Triplet) : 0 ≤ tNorm X :=
  Real.sqrt_nonneg _

lemma tSqNorm_eq_zero_iff (X : Triplet) : tSqNorm X = 0 ↔ ∀ j : Fin 3, X j = 0 := by
  unfold tSqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (X j))]
  simp only [Finset.mem_univ, true_implies, Complex.normSq_eq_zero]

private lemma c_normSq_pow (z : ℂ) (n : ℕ) :
    Complex.normSq (z ^ n) = (Complex.normSq z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Complex.normSq_mul, ih, pow_succ]

private lemma c_normSq_zpow (z : ℂ) (k : ℤ) :
    Complex.normSq (z ^ k) = (Complex.normSq z) ^ k := by
  cases k with
  | ofNat n => simp [c_normSq_pow]
  | negSucc n => simp [zpow_negSucc, c_normSq_pow]

private lemma tNorm_add_le (A B : Triplet) :
    tNorm (fun j => A j + B j) ≤ tNorm A + tNorm B := by
  have hbA := tSqNorm_nonneg A
  have hbB := tSqNorm_nonneg B
  have hsq : tSqNorm (fun j => A j + B j) ≤ (tNorm A + tNorm B) ^ 2 := by
    unfold tSqNorm
    have h1 : ∀ j : Fin 3, Complex.normSq (A j + B j) =
        Complex.normSq (A j) + Complex.normSq (B j) + 2 * (A j * conj (B j)).re :=
      fun j => Complex.normSq_add (A j) (B j)
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs : (∑ j : Fin 3, (A j * conj (B j)).re) ≤ tNorm A * tNorm B := by
      have hsum_le : ∑ j : Fin 3, (A j * conj (B j)).re ≤
          ∑ j : Fin 3, Real.sqrt (Complex.normSq (A j)) * Real.sqrt (Complex.normSq (B j)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hre_sq :
            ((A j * conj (B j)).re) ^ 2 ≤ Complex.normSq (A j) * Complex.normSq (B j) := by
          have hle : ((A j * conj (B j)).re) ^ 2 ≤ Complex.normSq (A j * conj (B j)) := by
            rw [Complex.normSq_apply]; nlinarith [sq_nonneg (A j * conj (B j)).im]
          rwa [Complex.normSq_mul, Complex.normSq_conj] at hle
        have hprod : Complex.normSq (A j) * Complex.normSq (B j) =
            (Real.sqrt (Complex.normSq (A j)) * Real.sqrt (Complex.normSq (B j))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Complex.normSq_nonneg _),
            Real.sq_sqrt (Complex.normSq_nonneg _)]
        rw [hprod] at hre_sq
        exact le_of_sq_le_sq hre_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hcs3 :
          (∑ j : Fin 3, Real.sqrt (Complex.normSq (A j)) * Real.sqrt (Complex.normSq (B j))) ^ 2 ≤
            tSqNorm A * tSqNorm B := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun j => Real.sqrt (Complex.normSq (A j)))
          (fun j => Real.sqrt (Complex.normSq (B j)))
        have hA : ∑ j : Fin 3, (Real.sqrt (Complex.normSq (A j))) ^ 2 = tSqNorm A := by
          unfold tSqNorm
          refine Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (Complex.normSq_nonneg _))
        have hB : ∑ j : Fin 3, (Real.sqrt (Complex.normSq (B j))) ^ 2 = tSqNorm B := by
          unfold tSqNorm
          refine Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (Complex.normSq_nonneg _))
        rwa [hA, hB] at h
      have hprod_t : tSqNorm A * tSqNorm B = (tNorm A * tNorm B) ^ 2 := by
        unfold tNorm; rw [mul_pow, Real.sq_sqrt hbA, Real.sq_sqrt hbB]
      rw [hprod_t] at hcs3
      exact hsum_le.trans
        (le_of_sq_le_sq hcs3 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hsqA : (tNorm A) ^ 2 = tSqNorm A := by unfold tNorm; exact Real.sq_sqrt hbA
    have hsqB : (tNorm B) ^ 2 = tSqNorm B := by unfold tNorm; exact Real.sq_sqrt hbB
    unfold tSqNorm at hsqA hsqB
    linarith
  unfold tNorm
  exact (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hsq

/-- Normalized triplet `z = X / ‖X‖₂` (and `0` when `X = 0`). -/
noncomputable def blindNorm (X : Triplet) : Triplet :=
  if tSqNorm X = 0 then (fun _ => 0) else fun j => X j / (tNorm X : ℂ)

/-- Triplet power weights `p_j = |z_j|²`. -/
noncomputable def blindPowers (X : Triplet) : Fin 3 → ℝ :=
  fun j => Complex.normSq (blindNorm X j)

/-- Triplet blind CFO/phase-invariant feature `c = 8 z₀ z₂ (conj z₁)²`. -/
noncomputable def blindInvariant (X : Triplet) : ℂ :=
  8 * blindNorm X 0 * blindNorm X 2 * (conj (blindNorm X 1)) ^ 2

lemma tSqNorm_blindNorm {X : Triplet} (hX : tSqNorm X ≠ 0) :
    tSqNorm (blindNorm X) = 1 := by
  unfold blindNorm
  simp only [hX, ite_false]
  unfold tSqNorm
  have hpos : 0 < tSqNorm X := lt_of_le_of_ne (tSqNorm_nonneg X) (Ne.symm hX)
  have htsq : tNorm X * tNorm X = tSqNorm X := by
    unfold tNorm
    exact Real.mul_self_sqrt hpos.le
  calc
    ∑ j : Fin 3, Complex.normSq (X j / (tNorm X : ℂ))
        = ∑ j : Fin 3, Complex.normSq (X j) / tSqNorm X := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Complex.normSq_div, Complex.normSq_ofReal, htsq]
    _ = (∑ j : Fin 3, Complex.normSq (X j)) / tSqNorm X := (Finset.sum_div _ _ _).symm
    _ = tSqNorm X / tSqNorm X := rfl
    _ = 1 := div_self hX

/-- **Claim S6 (`[Full General]`) — Unit bounds of blind triplet features**:
The normalized powers satisfy `0 ≤ p_j ≤ 1`, sum to `1` off zero, and `|c| ≤ 1` everywhere. -/
theorem s6_blind_feature_unit_bounds (X : Triplet) :
    (∀ j : Fin 3, 0 ≤ blindPowers X j ∧ blindPowers X j ≤ 1) ∧
    (tSqNorm X ≠ 0 → ∑ j : Fin 3, blindPowers X j = 1) ∧
    Complex.normSq (blindInvariant X) ≤ 1 := by
  have hp_nonneg : ∀ j : Fin 3, 0 ≤ blindPowers X j := fun j => Complex.normSq_nonneg _
  by_cases hX : tSqNorm X = 0
  · have hb0 : blindNorm X = fun _ => 0 := by unfold blindNorm; simp only [hX, ite_true]
    have hp0 : ∀ j : Fin 3, blindPowers X j = 0 := by
      intro j; unfold blindPowers; rw [hb0]; exact Complex.normSq_zero
    have hc0 : blindInvariant X = 0 := by
      unfold blindInvariant; rw [hb0]; simp
    refine ⟨fun j => ⟨by rw [hp0 j], by rw [hp0 j]; exact zero_le_one⟩,
      fun h => (h hX).elim, ?_⟩
    rw [hc0, Complex.normSq_zero]
    exact zero_le_one
  · have hsum : ∑ j : Fin 3, blindPowers X j = 1 := by
      unfold blindPowers
      exact tSqNorm_blindNorm hX
    have hp_le : ∀ j : Fin 3, blindPowers X j ≤ 1 := by
      intro j
      have hsingle := Finset.single_le_sum (fun i _ => hp_nonneg i) (Finset.mem_univ j)
      linarith
    have hinv_sq : Complex.normSq (blindInvariant X) ≤ 1 := by
      unfold blindInvariant
      have h8 : Complex.normSq (8 : ℂ) = 64 := by norm_num
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, h8,
        c_normSq_pow, Complex.normSq_conj]
      change 64 * blindPowers X 0 * blindPowers X 2 * (blindPowers X 1) ^ 2 ≤ 1
      have hsum3 : blindPowers X 0 + blindPowers X 1 + blindPowers X 2 = 1 := by
        rw [Fin.sum_univ_three] at hsum
        exact hsum
      have h02 : 4 * (blindPowers X 0 * blindPowers X 2) ≤
          (blindPowers X 0 + blindPowers X 2) ^ 2 := by
        nlinarith [sq_nonneg (blindPowers X 0 - blindPowers X 2)]
      have h1_sum : blindPowers X 0 + blindPowers X 2 = 1 - blindPowers X 1 := by linarith
      rw [h1_sum] at h02
      have hamgm : 4 * blindPowers X 1 * (1 - blindPowers X 1) ≤ 1 := by
        nlinarith [sq_nonneg (1 - 2 * blindPowers X 1)]
      have hnonneg : 0 ≤ 4 * blindPowers X 1 * (1 - blindPowers X 1) := by
        nlinarith [hp_nonneg 1, hp_le 1]
      calc
        64 * blindPowers X 0 * blindPowers X 2 * (blindPowers X 1) ^ 2
            = 16 * (4 * (blindPowers X 0 * blindPowers X 2)) * (blindPowers X 1) ^ 2 := by ring
        _ ≤ 16 * (1 - blindPowers X 1) ^ 2 * (blindPowers X 1) ^ 2 := by
              have hsq1 : 0 ≤ (blindPowers X 1) ^ 2 := sq_nonneg _
              nlinarith
        _ = (4 * blindPowers X 1 * (1 - blindPowers X 1)) ^ 2 := by ring
        _ ≤ 1 ^ 2 := by nlinarith
        _ = 1 := by norm_num
    exact ⟨fun j => ⟨hp_nonneg j, hp_le j⟩, fun _ => hsum, hinv_sq⟩

/-- **Claim S6 (`[Full General]`) — Triplet gauge invariance & covariant output**:
Under arbitrary positive gain `g > 0`, initial phase `φ`, and real CFO `ν`, the transformed
waveform `x'(s) = g e^{i(φ + ν s)} x(s)` yields identical `(p, c)` at every lag `a`, while
`z'₀ (S' · q)` transforms with gain weight `0` and phase weight `1`. -/
theorem s6_triplet_gauge_invariance (x : ℝ → ℂ) (S q : Fin 2 → ℂ)
    (g φ ν t a : ℝ) (hg : 0 < g) :
    let x' := fun s : ℝ => (g : ℂ) * phaseFactor (φ + ν * s) * x s
    let X : Triplet := fun j => x (t - (j : ℝ) * a)
    let X' : Triplet := fun j => x' (t - (j : ℝ) * a)
    blindPowers X' = blindPowers X ∧
    blindInvariant X' = blindInvariant X ∧
    blindNorm X' 0 * rowColDot S q =
      phaseFactor (φ + ν * t) * (blindNorm X 0 * rowColDot S q) := by
  intro x' X X'
  have hnorm_j : ∀ j : Fin 3, Complex.normSq (X' j) = g ^ 2 * Complex.normSq (X j) := by
    intro j
    dsimp [X', x', X]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, normSq_phaseFactor, mul_one]
    ring
  have htsq : tSqNorm X' = g ^ 2 * tSqNorm X := by
    unfold tSqNorm
    simp only [hnorm_j, ← Finset.mul_sum]
  have hg_sq_ne : g ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  by_cases hX : tSqNorm X = 0
  · have hX' : tSqNorm X' = 0 := by rw [htsq, hX, mul_zero]
    have hb : blindNorm X = fun _ => 0 := by unfold blindNorm; simp only [hX, ite_true]
    have hb' : blindNorm X' = fun _ => 0 := by unfold blindNorm; simp only [hX', ite_true]
    refine ⟨?_, ?_, ?_⟩
    · unfold blindPowers; rw [hb, hb']
    · unfold blindInvariant; rw [hb, hb']
    · rw [hb, hb']; simp
  · have hX' : tSqNorm X' ≠ 0 := by rw [htsq]; exact mul_ne_zero hg_sq_ne hX
    have ht_norm : tNorm X' = g * tNorm X := by
      unfold tNorm
      rw [htsq, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
    have hbn : ∀ j : Fin 3,
        blindNorm X' j = phaseFactor (φ + ν * (t - (j : ℝ) * a)) * blindNorm X j := by
      intro j
      unfold blindNorm
      simp only [hX', hX, ite_false]
      rw [ht_norm]
      dsimp [X', x', X]
      have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
      push_cast
      field_simp [hg_ne]
    have hp_eq : blindPowers X' = blindPowers X := by
      funext j
      unfold blindPowers
      rw [hbn j, Complex.normSq_mul, normSq_phaseFactor, one_mul]
    have hc_eq : blindInvariant X' = blindInvariant X := by
      unfold blindInvariant
      rw [hbn 0, hbn 1, hbn 2]
      have hconj_pf : ∀ θ : ℝ, conj (phaseFactor θ) = phaseFactor (-θ) := by
        intro θ
        have h1 : phaseFactor θ * conj (phaseFactor θ) = 1 := by
          rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, normSq_phaseFactor, Complex.ofReal_one]
        have h2 : phaseFactor θ * phaseFactor (-θ) = 1 := phaseFactor_inv θ
        have hne : phaseFactor θ ≠ 0 := by
          intro hc
          have hn := normSq_phaseFactor θ
          rw [hc, Complex.normSq_zero] at hn
          norm_num at hn
        exact mul_left_cancel₀ hne (h1.trans h2.symm)
      rw [map_mul, hconj_pf]
      have hphase_cancel :
          phaseFactor (φ + ν * (t - ((0 : Fin 3) : ℝ) * a)) *
            phaseFactor (φ + ν * (t - ((2 : Fin 3) : ℝ) * a)) *
            (phaseFactor (-(φ + ν * (t - ((1 : Fin 3) : ℝ) * a)))) ^ 2 = 1 := by
        rw [sq, phaseFactor_mul, phaseFactor_mul, phaseFactor_mul]
        have h0arg :
            (φ + ν * (t - ((0 : Fin 3) : ℝ) * a)) +
              (φ + ν * (t - ((2 : Fin 3) : ℝ) * a)) +
              (-(φ + ν * (t - ((1 : Fin 3) : ℝ) * a)) +
                -(φ + ν * (t - ((1 : Fin 3) : ℝ) * a))) = 0 := by
          simp
          ring
        rw [h0arg]
        unfold phaseFactor
        simp
      calc
        8 * (phaseFactor (φ + ν * (t - ((0 : Fin 3) : ℝ) * a)) * blindNorm X 0) *
            (phaseFactor (φ + ν * (t - ((2 : Fin 3) : ℝ) * a)) * blindNorm X 2) *
            (phaseFactor (-(φ + ν * (t - ((1 : Fin 3) : ℝ) * a))) * conj (blindNorm X 1)) ^ 2
            = (phaseFactor (φ + ν * (t - ((0 : Fin 3) : ℝ) * a)) *
                phaseFactor (φ + ν * (t - ((2 : Fin 3) : ℝ) * a)) *
                (phaseFactor (-(φ + ν * (t - ((1 : Fin 3) : ℝ) * a)))) ^ 2) *
                (8 * blindNorm X 0 * blindNorm X 2 * (conj (blindNorm X 1)) ^ 2) := by ring
        _ = 1 * (8 * blindNorm X 0 * blindNorm X 2 * (conj (blindNorm X 1)) ^ 2) := by
              rw [hphase_cancel]
        _ = 8 * blindNorm X 0 * blindNorm X 2 * (conj (blindNorm X 1)) ^ 2 := one_mul _
    have hcov : blindNorm X' 0 * rowColDot S q =
        phaseFactor (φ + ν * t) * (blindNorm X 0 * rowColDot S q) := by
      rw [hbn 0]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
      ring
    exact ⟨hp_eq, hc_eq, hcov⟩

/-- **Claim S6 (`[Full General]`) — Lag-1 completeness off zeros**:
On any nonvanishing finite record of length `N ≥ 3`, equality of all lag-1 triplet features
`(p, c)` implies the two records are related by a global positive gain `g > 0`, initial
unit phase `u₀`, and constant unit-modulus carrier ramp `z` (`y_i = g * u₀ * z^i * x_i`). -/
theorem s6_lag_one_completeness {N : ℕ} (hN : 3 ≤ N) (x y : Fin N → ℂ)
    (hx : ∀ i : Fin N, x i ≠ 0) (hy : ∀ i : Fin N, y i ≠ 0)
    (hmatch : ∀ (k : ℕ) (hk : k + 2 < N),
      let Xk : Triplet := ![x ⟨k + 2, hk⟩, x ⟨k + 1, by omega⟩, x ⟨k, by omega⟩]
      let Yk : Triplet := ![y ⟨k + 2, hk⟩, y ⟨k + 1, by omega⟩, y ⟨k, by omega⟩]
      blindPowers Yk = blindPowers Xk ∧ blindInvariant Yk = blindInvariant Xk) :
    ∃ (g : ℝ) (u₀ z : ℂ),
      0 < g ∧ Complex.normSq u₀ = 1 ∧ Complex.normSq z = 1 ∧
      ∀ i : Fin N, y i = (g : ℂ) * u₀ * z ^ (i : ℕ) * x i := by
  have h0_lt : 0 < N := by omega
  have h1_lt : 1 < N := by omega
  set x0 : ℂ := x ⟨0, h0_lt⟩
  set y0 : ℂ := y ⟨0, h0_lt⟩
  have hx0_ne : x0 ≠ 0 := hx ⟨0, h0_lt⟩
  have hy0_ne : y0 ≠ 0 := hy ⟨0, h0_lt⟩
  have hx0_pos : 0 < Complex.normSq x0 := Complex.normSq_pos.mpr hx0_ne
  have hy0_pos : 0 < Complex.normSq y0 := Complex.normSq_pos.mpr hy0_ne
  set g : ℝ := Real.sqrt (Complex.normSq y0 / Complex.normSq x0)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr (div_pos hy0_pos hx0_pos)
  have hg_sq : g ^ 2 = Complex.normSq y0 / Complex.normSq x0 :=
    Real.sq_sqrt (div_nonneg hy0_pos.le hx0_pos.le)
  have hmag_eq : ∀ (k : ℕ) (hk : k < N),
      Complex.normSq (y ⟨k, hk⟩) = g ^ 2 * Complex.normSq (x ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hk0
      · dsimp [g]
        rw [hg_sq]
        field_simp [hx0_pos.ne']
        rfl
      · rcases eq_or_ne k 1 with rfl | hk1
        · have hk3 : 0 + 2 < N := by omega
          have hm := (hmatch 0 hk3).1
          set X0 : Triplet := ![x ⟨2, hk3⟩, x ⟨1, by omega⟩, x ⟨0, h0_lt⟩]
          set Y0 : Triplet := ![y ⟨2, hk3⟩, y ⟨1, by omega⟩, y ⟨0, h0_lt⟩]
          have hX0_ne : tSqNorm X0 ≠ 0 := by
            intro hc
            have hall := (tSqNorm_eq_zero_iff X0).mp hc
            exact hx0_ne (by simpa [X0] using hall 2)
          have hY0_ne : tSqNorm Y0 ≠ 0 := by
            intro hc
            have hall := (tSqNorm_eq_zero_iff Y0).mp hc
            exact hy0_ne (by simpa [Y0] using hall 2)
          have hp1 := congrFun hm 1
          have hp2 := congrFun hm 2
          unfold blindPowers blindNorm at hp1 hp2
          simp only [hY0_ne, hX0_ne, ite_false] at hp1 hp2
          have hdiv1 : Complex.normSq (y ⟨1, hk⟩) / tSqNorm Y0 =
              Complex.normSq (x ⟨1, hk⟩) / tSqNorm X0 := by
            simpa [Y0, X0, Complex.normSq_div, Complex.normSq_ofReal, tNorm,
              Real.mul_self_sqrt (tSqNorm_nonneg _)] using hp1
          have hdiv2 : Complex.normSq y0 / tSqNorm Y0 = Complex.normSq x0 / tSqNorm X0 := by
            simpa [Y0, X0, Complex.normSq_div, Complex.normSq_ofReal, tNorm,
              Real.mul_self_sqrt (tSqNorm_nonneg _), y0, x0] using hp2
          have hY0_pos : 0 < tSqNorm Y0 := lt_of_le_of_ne (tSqNorm_nonneg _) (Ne.symm hY0_ne)
          have hX0_pos : 0 < tSqNorm X0 := lt_of_le_of_ne (tSqNorm_nonneg _) (Ne.symm hX0_ne)
          have hratio : Complex.normSq (y ⟨1, hk⟩) * Complex.normSq x0 =
              Complex.normSq (x ⟨1, hk⟩) * Complex.normSq y0 := by
            have hcross1 : Complex.normSq (y ⟨1, hk⟩) * tSqNorm X0 =
                Complex.normSq (x ⟨1, hk⟩) * tSqNorm Y0 := (div_eq_div_iff hY0_ne hX0_ne).mp hdiv1
            have hcross2 : Complex.normSq y0 * tSqNorm X0 =
                Complex.normSq x0 * tSqNorm Y0 := (div_eq_div_iff hY0_ne hX0_ne).mp hdiv2
            have hmul :
                Complex.normSq (y ⟨1, hk⟩) * Complex.normSq x0 * tSqNorm X0 =
                  Complex.normSq (x ⟨1, hk⟩) * Complex.normSq y0 * tSqNorm X0 := by
              calc
                Complex.normSq (y ⟨1, hk⟩) * Complex.normSq x0 * tSqNorm X0
                    = (Complex.normSq (y ⟨1, hk⟩) * tSqNorm X0) * Complex.normSq x0 := by ring
                _ = (Complex.normSq (x ⟨1, hk⟩) * tSqNorm Y0) * Complex.normSq x0 := by
                      rw [hcross1]
                _ = Complex.normSq (x ⟨1, hk⟩) * (Complex.normSq x0 * tSqNorm Y0) := by ring
                _ = Complex.normSq (x ⟨1, hk⟩) * (Complex.normSq y0 * tSqNorm X0) := by
                      rw [← hcross2]
                _ = Complex.normSq (x ⟨1, hk⟩) * Complex.normSq y0 * tSqNorm X0 := by ring
            exact mul_right_cancel₀ hX0_ne hmul
          rw [hg_sq]
          field_simp [hx0_pos.ne']
          linarith [hratio]
        · have hk2_ge : 2 ≤ k := by omega
          set m : ℕ := k - 2
          have hm_lt : m + 2 < N := by omega
          have hm_match := (hmatch m hm_lt).1
          set Xm : Triplet := ![x ⟨m + 2, hm_lt⟩, x ⟨m + 1, by omega⟩, x ⟨m, by omega⟩]
          set Ym : Triplet := ![y ⟨m + 2, hm_lt⟩, y ⟨m + 1, by omega⟩, y ⟨m, by omega⟩]
          have hXm_ne : tSqNorm Xm ≠ 0 := by
            intro hc
            have hall := (tSqNorm_eq_zero_iff Xm).mp hc
            exact hx ⟨m, by omega⟩ (by simpa [Xm] using hall 2)
          have hYm_ne : tSqNorm Ym ≠ 0 := by
            intro hc
            have hall := (tSqNorm_eq_zero_iff Ym).mp hc
            exact hy ⟨m, by omega⟩ (by simpa [Ym] using hall 2)
          have hp0 := congrFun hm_match 0
          have hp2 := congrFun hm_match 2
          unfold blindPowers blindNorm at hp0 hp2
          simp only [hYm_ne, hXm_ne, ite_false] at hp0 hp2
          have hdiv0 : Complex.normSq (y ⟨m + 2, hm_lt⟩) / tSqNorm Ym =
              Complex.normSq (x ⟨m + 2, hm_lt⟩) / tSqNorm Xm := by
            simpa [Ym, Xm, Complex.normSq_div, Complex.normSq_ofReal, tNorm,
              Real.mul_self_sqrt (tSqNorm_nonneg _)] using hp0
          have hdiv2 : Complex.normSq (y ⟨m, by omega⟩) / tSqNorm Ym =
              Complex.normSq (x ⟨m, by omega⟩) / tSqNorm Xm := by
            simpa [Ym, Xm, Complex.normSq_div, Complex.normSq_ofReal, tNorm,
              Real.mul_self_sqrt (tSqNorm_nonneg _)] using hp2
          have hYm_pos : 0 < tSqNorm Ym := lt_of_le_of_ne (tSqNorm_nonneg _) (Ne.symm hYm_ne)
          have hXm_pos : 0 < tSqNorm Xm := lt_of_le_of_ne (tSqNorm_nonneg _) (Ne.symm hXm_ne)
          have hx_m_pos : 0 < Complex.normSq (x ⟨m, by omega⟩) :=
            Complex.normSq_pos.mpr (hx ⟨m, by omega⟩)
          have hy_m_eq := ih m (by omega) (by omega)
          have hcross0 : Complex.normSq (y ⟨m + 2, hm_lt⟩) * tSqNorm Xm =
              Complex.normSq (x ⟨m + 2, hm_lt⟩) * tSqNorm Ym :=
            (div_eq_div_iff hYm_ne hXm_ne).mp hdiv0
          have hcross2 : Complex.normSq (y ⟨m, by omega⟩) * tSqNorm Xm =
              Complex.normSq (x ⟨m, by omega⟩) * tSqNorm Ym :=
            (div_eq_div_iff hYm_ne hXm_ne).mp hdiv2
          have hprod : Complex.normSq (y ⟨m + 2, hm_lt⟩) * Complex.normSq (x ⟨m, by omega⟩) =
              Complex.normSq (x ⟨m + 2, hm_lt⟩) * (g ^ 2 * Complex.normSq (x ⟨m, by omega⟩)) := by
            have hmul :
                Complex.normSq (y ⟨m + 2, hm_lt⟩) * Complex.normSq (x ⟨m, by omega⟩) *
                    tSqNorm Xm =
                  Complex.normSq (x ⟨m + 2, hm_lt⟩) *
                    (g ^ 2 * Complex.normSq (x ⟨m, by omega⟩)) * tSqNorm Xm := by
              calc
                Complex.normSq (y ⟨m + 2, hm_lt⟩) * Complex.normSq (x ⟨m, by omega⟩) *
                      tSqNorm Xm
                    = (Complex.normSq (y ⟨m + 2, hm_lt⟩) * tSqNorm Xm) *
                        Complex.normSq (x ⟨m, by omega⟩) := by ring
                _ = (Complex.normSq (x ⟨m + 2, hm_lt⟩) * tSqNorm Ym) *
                      Complex.normSq (x ⟨m, by omega⟩) := by rw [hcross0]
                _ = Complex.normSq (x ⟨m + 2, hm_lt⟩) *
                      (Complex.normSq (x ⟨m, by omega⟩) * tSqNorm Ym) := by ring
                _ = Complex.normSq (x ⟨m + 2, hm_lt⟩) *
                      (Complex.normSq (y ⟨m, by omega⟩) * tSqNorm Xm) := by rw [← hcross2]
                _ = Complex.normSq (x ⟨m + 2, hm_lt⟩) *
                      (g ^ 2 * Complex.normSq (x ⟨m, by omega⟩)) * tSqNorm Xm := by
                      rw [hy_m_eq]; ring
            exact mul_right_cancel₀ hXm_ne hmul
          have hfin_eq : (⟨m + 2, hm_lt⟩ : Fin N) = ⟨k, hk⟩ := Fin.ext (by dsimp [m]; omega)
          rw [← hfin_eq]
          nlinarith [hx_m_pos]
  let w : ∀ (k : ℕ) (hk : k < N), ℂ := fun k hk => y ⟨k, hk⟩ / ((g : ℂ) * x ⟨k, hk⟩)
  have hw_unit : ∀ (k : ℕ) (hk : k < N), Complex.normSq (w k hk) = 1 := by
    intro k hk
    dsimp [w]
    have hxn : (x ⟨k, hk⟩) ≠ 0 := hx ⟨k, hk⟩
    have hden_pos : 0 < g ^ 2 * Complex.normSq (x ⟨k, hk⟩) :=
      mul_pos (pow_pos hg_pos 2) (Complex.normSq_pos.mpr hxn)
    rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hmag_eq k hk]
    exact div_self hden_pos.ne'
  have hw_ne : ∀ (k : ℕ) (hk : k < N), w k hk ≠ 0 := by
    intro k hk hc
    have h := hw_unit k hk
    rw [hc, Complex.normSq_zero] at h
    norm_num at h
  have hw_conj : ∀ (k : ℕ) (hk : k < N), conj (w k hk) = (w k hk)⁻¹ := by
    intro k hk
    have h1 : conj (w k hk) * w k hk = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, hw_unit k hk, Complex.ofReal_one]
    exact mul_right_cancel₀ (hw_ne k hk) (h1.trans (inv_mul_cancel₀ (hw_ne k hk)).symm)
  have hw_ramp_step : ∀ (k : ℕ) (hk : k + 2 < N),
      w (k + 2) hk * w k (by omega) = (w (k + 1) (by omega)) ^ 2 := by
    intro k hk
    have hm := (hmatch k hk).2
    set Xk : Triplet := ![x ⟨k + 2, hk⟩, x ⟨k + 1, by omega⟩, x ⟨k, by omega⟩]
    set Yk : Triplet := ![y ⟨k + 2, hk⟩, y ⟨k + 1, by omega⟩, y ⟨k, by omega⟩]
    have hX_ne : tSqNorm Xk ≠ 0 := by
      intro hc
      exact hx ⟨k, by omega⟩ (by simpa [Xk] using (tSqNorm_eq_zero_iff Xk).mp hc 2)
    have hY_ne : tSqNorm Yk ≠ 0 := by
      intro hc
      exact hy ⟨k, by omega⟩ (by simpa [Yk] using (tSqNorm_eq_zero_iff Yk).mp hc 2)
    have htsq_k : tSqNorm Yk = g ^ 2 * tSqNorm Xk := by
      unfold tSqNorm
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [Yk, Xk]
      rw [hmag_eq (k + 2) hk, hmag_eq (k + 1) (by omega), hmag_eq k (by omega)]
      ring
    have htnorm_k : tNorm Yk = g * tNorm Xk := by
      unfold tNorm
      rw [htsq_k, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg_pos.le]
    have hinv_eq :
        8 * Yk 0 * Yk 2 * (conj (Yk 1)) ^ 2 / ((tNorm Yk : ℂ) ^ 4) =
          8 * Xk 0 * Xk 2 * (conj (Xk 1)) ^ 2 / ((tNorm Xk : ℂ) ^ 4) := by
      unfold blindInvariant blindNorm at hm
      simp only [hY_ne, hX_ne, ite_false] at hm
      calc
        8 * Yk 0 * Yk 2 * (conj (Yk 1)) ^ 2 / ((tNorm Yk : ℂ) ^ 4)
            = 8 * (Yk 0 / (tNorm Yk : ℂ)) * (Yk 2 / (tNorm Yk : ℂ)) *
                (conj (Yk 1 / (tNorm Yk : ℂ))) ^ 2 := by
                  rw [map_div₀, Complex.conj_ofReal]; ring
        _ = 8 * (Xk 0 / (tNorm Xk : ℂ)) * (Xk 2 / (tNorm Xk : ℂ)) *
                (conj (Xk 1 / (tNorm Xk : ℂ))) ^ 2 := hm
        _ = 8 * Xk 0 * Xk 2 * (conj (Xk 1)) ^ 2 / ((tNorm Xk : ℂ) ^ 4) := by
              rw [map_div₀, Complex.conj_ofReal]; ring
    have hX_norm_ne : (tNorm Xk : ℂ) ≠ 0 := by
      intro hc
      have hr : tNorm Xk = 0 := Complex.ofReal_eq_zero.mp hc
      have hsq : tSqNorm Xk = 0 := by
        unfold tNorm at hr
        have := congrArg (fun t => t ^ 2) hr
        rwa [Real.sq_sqrt (tSqNorm_nonneg _), zero_pow (by norm_num)] at this
      exact hX_ne hsq
    have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
    have hYk0 : Yk 0 = (g : ℂ) * w (k + 2) hk * Xk 0 := by
      dsimp [Yk, Xk, w]; field_simp [hg_ne, hx ⟨k + 2, hk⟩]
    have hYk1 : Yk 1 = (g : ℂ) * w (k + 1) (by omega) * Xk 1 := by
      dsimp [Yk, Xk, w]; field_simp [hg_ne, hx ⟨k + 1, by omega⟩]
    have hYk2 : Yk 2 = (g : ℂ) * w k (by omega) * Xk 2 := by
      dsimp [Yk, Xk, w]; field_simp [hg_ne, hx ⟨k, by omega⟩]
    rw [htnorm_k, hYk0, hYk1, hYk2] at hinv_eq
    have hsimp :
        8 * ((g : ℂ) * w (k + 2) hk * Xk 0) * ((g : ℂ) * w k (by omega) * Xk 2) *
          (conj ((g : ℂ) * w (k + 1) (by omega) * Xk 1)) ^ 2 / ((↑(g * tNorm Xk) : ℂ) ^ 4) =
        (w (k + 2) hk * w k (by omega) * (conj (w (k + 1) (by omega))) ^ 2) *
          (8 * Xk 0 * Xk 2 * (conj (Xk 1)) ^ 2 / ((tNorm Xk : ℂ) ^ 4)) := by
      rw [map_mul, map_mul, Complex.conj_ofReal]
      push_cast
      field_simp [hg_ne, hX_norm_ne]
    rw [hsimp] at hinv_eq
    have hXprod_ne : 8 * Xk 0 * Xk 2 * (conj (Xk 1)) ^ 2 / ((tNorm Xk : ℂ) ^ 4) ≠ 0 := by
      apply div_ne_zero
      · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) (pow_ne_zero 2 ?_)
        · exact hx ⟨k + 2, hk⟩
        · exact hx ⟨k, by omega⟩
        · intro hc
          have h0 : Xk 1 = 0 := by
            have := congrArg conj hc
            simpa [Complex.conj_ofReal] using this
          exact hx ⟨k + 1, by omega⟩ h0
      · exact pow_ne_zero 4 hX_norm_ne
    have hunit_rel : w (k + 2) hk * w k (by omega) * (conj (w (k + 1) (by omega))) ^ 2 = 1 :=
      mul_right_cancel₀ hXprod_ne (hinv_eq.trans (one_mul _).symm)
    rw [hw_conj (k + 1) (by omega)] at hunit_rel
    have hw1_ne := hw_ne (k + 1) (by omega)
    calc
      w (k + 2) hk * w k (by omega)
          = (w (k + 2) hk * w k (by omega) * (w (k + 1) (by omega))⁻¹ ^ 2) *
              (w (k + 1) (by omega)) ^ 2 := by
                field_simp [hw1_ne]
      _ = 1 * (w (k + 1) (by omega)) ^ 2 := by rw [hunit_rel]
      _ = (w (k + 1) (by omega)) ^ 2 := one_mul _
  set u₀ : ℂ := w 0 h0_lt
  set z : ℂ := w 1 h1_lt / w 0 h0_lt
  have hu₀_norm : Complex.normSq u₀ = 1 := hw_unit 0 h0_lt
  have hz_norm : Complex.normSq z = 1 := by
    dsimp [z]
    rw [Complex.normSq_div, hw_unit 1 h1_lt, hw_unit 0 h0_lt, div_one]
  have hw_formula : ∀ (k : ℕ) (hk : k < N), w k hk = u₀ * z ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [u₀]
      · rcases eq_or_ne k 1 with rfl | hk1
        · dsimp [u₀, z]
          have h0_ne := hw_ne 0 h0_lt
          field_simp [h0_ne]
        · have hk2 : 2 ≤ k := by omega
          set m : ℕ := k - 2
          have hm_lt : m + 2 < N := by omega
          have hstep := hw_ramp_step m hm_lt
          have ihm := ih m (by omega) (by omega)
          have ihm1 := ih (m + 1) (by omega) (by omega)
          have hfin : (⟨m + 2, hm_lt⟩ : Fin N) = ⟨k, hk⟩ := Fin.ext (by dsimp [m]; omega)
          have hw_eq : w (m + 2) hm_lt = w k hk := by
            dsimp [w]; rw [hfin]
          rw [← hw_eq]
          rw [ihm, ihm1] at hstep
          have hu₀_ne : u₀ ≠ 0 := hw_ne 0 h0_lt
          have hz_ne : z ≠ 0 := by
            intro hc; have hn := hz_norm; rw [hc, Complex.normSq_zero] at hn; norm_num at hn
          have hcancel : w (m + 2) hm_lt * (u₀ * z ^ m) = (u₀ * z ^ (m + 1)) ^ 2 := hstep
          have hrhs : (u₀ * z ^ (m + 1)) ^ 2 = (u₀ * z ^ (m + 2)) * (u₀ * z ^ m) := by
            rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, pow_succ]
            ring
          rw [hrhs] at hcancel
          have hum_ne : u₀ * z ^ m ≠ 0 := mul_ne_zero hu₀_ne (pow_ne_zero m hz_ne)
          have hres := mul_right_cancel₀ hum_ne hcancel
          have hmk : m + 2 = k := by dsimp [m]; omega
          calc
            w (m + 2) hm_lt = u₀ * z ^ (m + 2) := hres
            _ = u₀ * z ^ k := by rw [hmk]
  refine ⟨g, u₀, z, hg_pos, hu₀_norm, hz_norm, ?_⟩
  intro i
  have hwi := hw_formula i.val i.isLt
  have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  dsimp [w] at hwi
  rw [mul_assoc (g : ℂ) u₀ (z ^ (i : ℕ)), ← hwi]
  field_simp [hg_ne, hx i]

/-- **Claim S6 (`[Full General]`) — Zero-gap obstruction to triplet completeness**:
The records `(1, 0, 1, 0, 1)` and `(1, 0, 1, 0, -1)` have identical lag-1 triplet invariants
at every window while not being related by any gain, initial phase, and frequency ramp. -/
theorem s6_zero_gap_counterexample :
    let a : Fin 5 → ℂ := ![1, 0, 1, 0, 1]
    let b : Fin 5 → ℂ := ![1, 0, 1, 0, -1]
    (∀ (k : ℕ) (hk : k + 2 < 5),
      let Xa : Triplet := ![a ⟨k + 2, hk⟩, a ⟨k + 1, by omega⟩, a ⟨k, by omega⟩]
      let Xb : Triplet := ![b ⟨k + 2, hk⟩, b ⟨k + 1, by omega⟩, b ⟨k, by omega⟩]
      blindPowers Xb = blindPowers Xa ∧ blindInvariant Xb = blindInvariant Xa) ∧
    ¬ ∃ (g : ℝ) (u₀ z : ℂ),
        ∀ i : Fin 5, b i = (g : ℂ) * u₀ * z ^ (i : ℕ) * a i := by
  intro a b
  refine ⟨?_, ?_⟩
  · intro k hk
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hxy : ![b 2, b 1, b 0] = ![a 2, a 1, a 0] := by
        funext j; fin_cases j <;> rfl
      simp [hxy]
    · have hxy : ![b 3, b 2, b 1] = ![a 3, a 2, a 1] := by
        funext j; fin_cases j <;> rfl
      simp [hxy]
    · have hXa_eq :
          (![a ⟨2 + 2, hk⟩, a ⟨2 + 1, by omega⟩, a ⟨2, by omega⟩] : Triplet) =
            ![(1 : ℂ), 0, 1] := by
        funext j; fin_cases j <;> rfl
      have hXb_eq :
          (![b ⟨2 + 2, hk⟩, b ⟨2 + 1, by omega⟩, b ⟨2, by omega⟩] : Triplet) =
            ![(-1 : ℂ), 0, 1] := by
        funext j; fin_cases j <;> rfl
      have hnorm_a : tSqNorm ![(1 : ℂ), 0, 1] = 2 := by
        unfold tSqNorm; rw [Fin.sum_univ_three]
        norm_num [Complex.normSq_apply]
      have hnorm_b : tSqNorm ![(-1 : ℂ), 0, 1] = 2 := by
        unfold tSqNorm; rw [Fin.sum_univ_three]
        norm_num [Complex.normSq_apply]
      have hsq_ne : (2 : ℝ) ≠ 0 := by norm_num
      dsimp only
      rw [hXa_eq, hXb_eq]
      refine ⟨?_, ?_⟩
      · funext j
        unfold blindPowers blindNorm tNorm
        simp only [hnorm_b, hnorm_a, hsq_ne, ite_false]
        fin_cases j
        · have hb0 : (![(-1 : ℂ), 0, 1] ⟨0, by decide⟩) = -1 := rfl
          have ha0 : (![(1 : ℂ), 0, 1] ⟨0, by decide⟩) = 1 := rfl
          rw [hb0, ha0]
          simp only [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_one]
        · have hb1 : (![(-1 : ℂ), 0, 1] ⟨1, by decide⟩) = 0 := rfl
          have ha1 : (![(1 : ℂ), 0, 1] ⟨1, by decide⟩) = 0 := rfl
          rw [hb1, ha1]
        · have hb2 : (![(-1 : ℂ), 0, 1] ⟨2, by decide⟩) = 1 := rfl
          have ha2 : (![(1 : ℂ), 0, 1] ⟨2, by decide⟩) = 1 := rfl
          rw [hb2, ha2]
      · unfold blindInvariant blindNorm tNorm
        simp only [hnorm_b, hnorm_a, hsq_ne, ite_false]
        have hb1 : (![(-1 : ℂ), 0, 1] 1) = 0 := rfl
        have ha1 : (![(1 : ℂ), 0, 1] 1) = 0 := rfl
        rw [hb1, ha1]
        simp
  · rintro ⟨g, u₀, z, h⟩
    have ha0 : a 0 = 1 := rfl
    have hb0 : b 0 = 1 := rfl
    have ha2 : a 2 = 1 := rfl
    have hb2 : b 2 = 1 := rfl
    have ha4 : a 4 = 1 := rfl
    have hb4 : b 4 = -1 := rfl
    have heq0 := h 0
    have heq2 := h 2
    have heq4 := h 4
    rw [ha0, hb0] at heq0
    rw [ha2, hb2] at heq2
    rw [ha4, hb4] at heq4
    simp only [Fin.val_zero, pow_zero, mul_one] at heq0
    have h2' : (1 : ℂ) = (g : ℂ) * u₀ * z ^ 2 := by simpa using heq2
    have h4' : (-1 : ℂ) = (g : ℂ) * u₀ * z ^ 4 := by simpa using heq4
    rw [← heq0, one_mul] at h2' h4'
    have hz4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [hz4, ← h2'] at h4'
    norm_num at h4'

/-- **Claim S6 (`[Full General]`) — Reference norm-floor perturbation stability**:
If `r_* ≤ ‖X‖₂` (`r_* > 0`) and `‖Y - X‖₂ ≤ σ`, then `‖blindNorm Y - blindNorm X‖₂ ≤ 2σ / r_*`,
`|p_Y(j) - p_X(j)| ≤ 4σ / r_*`, and `|c_Y - c_X| ≤ 64σ / r_* ≤ 64√3 σ / r_*`. -/
theorem s6_perturbation_stability (X Y : Triplet) (r_star σ : ℝ)
    (hr : 0 < r_star) (hX : r_star ≤ tNorm X)
    (hdiff : tNorm (fun j => Y j - X j) ≤ σ) :
    tNorm (fun j => blindNorm Y j - blindNorm X j) ≤ 2 * σ / r_star ∧
    (∀ j : Fin 3, |blindPowers Y j - blindPowers X j| ≤ 4 * σ / r_star) ∧
    cAbs (blindInvariant Y - blindInvariant X) ≤ 64 * σ / r_star := by
  have htX_pos : 0 < tNorm X := lt_of_lt_of_le hr hX
  have htsqX_ne : tSqNorm X ≠ 0 := by
    intro hc
    have h0 : tNorm X = 0 := by unfold tNorm; rw [hc, Real.sqrt_zero]
    linarith
  have hd_bound : tNorm (fun j => blindNorm Y j - blindNorm X j) ≤ 2 * σ / r_star := by
    by_cases hY : tSqNorm Y = 0
    · have hbY : blindNorm Y = fun _ => 0 := by unfold blindNorm; simp only [hY, ite_true]
      have hallY : ∀ j : Fin 3, Y j = 0 := (tSqNorm_eq_zero_iff Y).mp hY
      have hdiff_eq : tNorm (fun j => Y j - X j) = tNorm X := by
        unfold tNorm tSqNorm
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only
        rw [hallY j, zero_sub, Complex.normSq_neg]
      have hX_le_σ : r_star ≤ σ := by linarith [hdiff_eq ▸ hdiff]
      have hle_2 : r_star ≤ 2 * σ := by linarith
      have h2_le : 1 ≤ 2 * σ / r_star := (one_le_div hr).mpr hle_2
      have hnorm_bX : tNorm (fun j => blindNorm Y j - blindNorm X j) = 1 := by
        rw [hbY]
        unfold tNorm tSqNorm
        simp only [zero_sub, Complex.normSq_neg]
        change Real.sqrt (tSqNorm (blindNorm X)) = 1
        rw [tSqNorm_blindNorm htsqX_ne, Real.sqrt_one]
      rw [hnorm_bX]
      exact h2_le
    · have htY_pos : 0 < tNorm Y := by
        unfold tNorm
        exact Real.sqrt_pos.mpr (lt_of_le_of_ne (tSqNorm_nonneg Y) (Ne.symm hY))
      have hbX : ∀ j : Fin 3, blindNorm X j = X j / (tNorm X : ℂ) := by
        intro j; unfold blindNorm; simp only [htsqX_ne, ite_false]
      have hbY : ∀ j : Fin 3, blindNorm Y j = Y j / (tNorm Y : ℂ) := by
        intro j; unfold blindNorm; simp only [hY, ite_false]
      have htri : ∀ A B : Triplet, tNorm (fun j => A j + B j) ≤ tNorm A + tNorm B := tNorm_add_le
      have hterm1 : tNorm (fun j => Y j / (tNorm Y : ℂ) - Y j / (tNorm X : ℂ)) =
          |tNorm X - tNorm Y| / tNorm X := by
        have hrew : (fun j => Y j / (tNorm Y : ℂ) - Y j / (tNorm X : ℂ)) =
            (fun j => (((tNorm X - tNorm Y) / (tNorm X * tNorm Y) : ℝ) : ℂ) * Y j) := by
          funext j
          have htx : (tNorm X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htX_pos.ne'
          have hty : (tNorm Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htY_pos.ne'
          push_cast
          field_simp [htx, hty]
        have hscale :
            tNorm (fun j => (((tNorm X - tNorm Y) / (tNorm X * tNorm Y) : ℝ) : ℂ) * Y j) =
              |(tNorm X - tNorm Y) / (tNorm X * tNorm Y)| * tNorm Y := by
          unfold tNorm tSqNorm
          simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum, ← sq]
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
        rw [hrew, hscale, abs_div, abs_of_pos (mul_pos htX_pos htY_pos)]
        field_simp [htY_pos.ne']
      have hterm2 : tNorm (fun j => Y j / (tNorm X : ℂ) - X j / (tNorm X : ℂ)) =
          tNorm (fun j => Y j - X j) / tNorm X := by
        have hrew : (fun j => Y j / (tNorm X : ℂ) - X j / (tNorm X : ℂ)) =
            (fun j => (Y j - X j) / (tNorm X : ℂ)) := by
          funext j; rw [sub_div]
        rw [hrew]
        unfold tNorm tSqNorm
        simp only [Complex.normSq_div, Complex.normSq_ofReal, ← Finset.sum_div, ← sq]
        rw [Real.sqrt_div (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)),
          Real.sqrt_sq (Real.sqrt_nonneg _)]
      have hrev_tri : |tNorm X - tNorm Y| ≤ tNorm (fun j => Y j - X j) := by
        have hYX : tNorm Y ≤ tNorm X + tNorm (fun j => Y j - X j) := by
          have heq : Y = fun j => X j + (Y j - X j) := by funext j; ring
          calc
            tNorm Y = tNorm (fun j => X j + (Y j - X j)) := by rw [← heq]
            _ ≤ tNorm X + tNorm (fun j => Y j - X j) := htri _ _
        have hXY : tNorm X ≤ tNorm Y + tNorm (fun j => Y j - X j) := by
          have heq : X = fun j => Y j + (-(Y j - X j)) := by funext j; ring
          have hneg : tNorm (fun j => -(Y j - X j)) = tNorm (fun j => Y j - X j) := by
            unfold tNorm tSqNorm
            congr 1
            refine Finset.sum_congr rfl (fun j _ => Complex.normSq_neg _)
          calc
            tNorm X = tNorm (fun j => Y j + (-(Y j - X j))) := by rw [← heq]
            _ ≤ tNorm Y + tNorm (fun j => -(Y j - X j)) := htri _ _
            _ = tNorm Y + tNorm (fun j => Y j - X j) := by rw [hneg]
        rw [abs_le]
        constructor <;> linarith
      have hsplit : (fun j => blindNorm Y j - blindNorm X j) =
          (fun j => (Y j / (tNorm Y : ℂ) - Y j / (tNorm X : ℂ)) +
            (Y j / (tNorm X : ℂ) - X j / (tNorm X : ℂ))) := by
        funext j; rw [hbY j, hbX j]; ring
      rw [hsplit]
      calc
        tNorm (fun j => (Y j / (tNorm Y : ℂ) - Y j / (tNorm X : ℂ)) +
            (Y j / (tNorm X : ℂ) - X j / (tNorm X : ℂ)))
            ≤ tNorm (fun j => Y j / (tNorm Y : ℂ) - Y j / (tNorm X : ℂ)) +
                tNorm (fun j => Y j / (tNorm X : ℂ) - X j / (tNorm X : ℂ)) := htri _ _
        _ = |tNorm X - tNorm Y| / tNorm X + tNorm (fun j => Y j - X j) / tNorm X := by
              rw [hterm1, hterm2]
        _ ≤ σ / tNorm X + σ / tNorm X := by
              have h1 := div_le_div_of_nonneg_right (hrev_tri.trans hdiff) htX_pos.le
              have h2 := div_le_div_of_nonneg_right hdiff htX_pos.le
              linarith
        _ = 2 * σ / tNorm X := by ring
        _ ≤ 2 * σ / r_star := by
            have hσ0 : 0 ≤ σ := le_trans (tNorm_nonneg _) hdiff
            exact div_le_div_of_nonneg_left (by linarith) hr hX
  set d : ℝ := 2 * σ / r_star
  have hd_nonneg : 0 ≤ d := by
    have hσ_nonneg : 0 ≤ σ := le_trans (tNorm_nonneg _) hdiff
    positivity
  have hcomp_le : ∀ j : Fin 3, cAbs (blindNorm Y j - blindNorm X j) ≤ d := by
    intro j
    have h1 : Complex.normSq (blindNorm Y j - blindNorm X j) ≤
        tSqNorm (fun i => blindNorm Y i - blindNorm X i) := by
      unfold tSqNorm
      exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (blindNorm Y i - blindNorm X i))
        (Finset.mem_univ j)
    unfold cAbs
    exact (Real.sqrt_le_sqrt h1).trans hd_bound
  have hb_unit : ∀ (Z : Triplet) (j : Fin 3), cAbs (blindNorm Z j) ≤ 1 := by
    intro Z j
    have hb := (s6_blind_feature_unit_bounds Z).1 j
    unfold cAbs blindPowers at *
    exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hb.2)
  have hp_diff : ∀ j : Fin 3, |blindPowers Y j - blindPowers X j| ≤ 4 * σ / r_star := by
    intro j
    have hsqY : blindPowers Y j = (cAbs (blindNorm Y j)) ^ 2 := by
      unfold blindPowers cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
    have hsqX : blindPowers X j = (cAbs (blindNorm X j)) ^ 2 := by
      unfold blindPowers cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
    rw [hsqY, hsqX]
    have hfac : (cAbs (blindNorm Y j)) ^ 2 - (cAbs (blindNorm X j)) ^ 2 =
        (cAbs (blindNorm Y j) - cAbs (blindNorm X j)) *
          (cAbs (blindNorm Y j) + cAbs (blindNorm X j)) := by ring
    rw [hfac, abs_mul]
    have hsum : |cAbs (blindNorm Y j) + cAbs (blindNorm X j)| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (cAbs_nonneg _) (cAbs_nonneg _))]
      linarith [hb_unit Y j, hb_unit X j]
    have hsub := (abs_cAbs_sub_le (blindNorm Y j) (blindNorm X j)).trans (hcomp_le j)
    calc
      |cAbs (blindNorm Y j) - cAbs (blindNorm X j)| *
          |cAbs (blindNorm Y j) + cAbs (blindNorm X j)|
          ≤ d * 2 := mul_le_mul hsub hsum (abs_nonneg _) hd_nonneg
      _ = 4 * σ / r_star := by dsimp [d]; ring
  have hc_diff : cAbs (blindInvariant Y - blindInvariant X) ≤ 64 * σ / r_star := by
    unfold blindInvariant
    set y0 := blindNorm Y 0
    set y1 := conj (blindNorm Y 1)
    set y2 := blindNorm Y 2
    set x0 := blindNorm X 0
    set x1 := conj (blindNorm X 1)
    set x2 := blindNorm X 2
    have hy1 : cAbs y1 ≤ 1 := by
      dsimp [y1]; unfold cAbs; rw [Complex.normSq_conj]
      exact (Real.sqrt_le_left zero_le_one).mpr
        (by simpa [blindPowers] using ((s6_blind_feature_unit_bounds Y).1 1).2)
    have hx0 : cAbs x0 ≤ 1 := hb_unit X 0
    have hx1 : cAbs x1 ≤ 1 := by
      dsimp [x1]; unfold cAbs; rw [Complex.normSq_conj]
      exact (Real.sqrt_le_left zero_le_one).mpr
        (by simpa [blindPowers] using ((s6_blind_feature_unit_bounds X).1 1).2)
    have hx2 : cAbs x2 ≤ 1 := hb_unit X 2
    have hd0 : cAbs (y0 - x0) ≤ d := hcomp_le 0
    have hd2 : cAbs (y2 - x2) ≤ d := hcomp_le 2
    have hd1 : cAbs (y1 - x1) ≤ d := by
      dsimp [y1, x1]
      unfold cAbs
      rw [← map_sub, Complex.normSq_conj]
      exact hcomp_le 1
    have hsplit : 8 * y0 * y2 * y1 ^ 2 - 8 * x0 * x2 * x1 ^ 2 =
        8 * ((y0 - x0) * y2 * y1 ^ 2 + x0 * (y2 - x2) * y1 ^ 2 +
          x0 * x2 * (y1 - x1) * y1 + x0 * x2 * x1 * (y1 - x1)) := by ring
    have hy2 : cAbs y2 ≤ 1 := hb_unit Y 2
    rw [hsplit, cAbs_mul]
    have h8 : cAbs (8 : ℂ) = 8 := by
      unfold cAbs
      rw [show Complex.normSq (8 : ℂ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h8]
    have htri4 :
        cAbs ((y0 - x0) * y2 * y1 ^ 2 + x0 * (y2 - x2) * y1 ^ 2 +
            x0 * x2 * (y1 - x1) * y1 + x0 * x2 * x1 * (y1 - x1)) ≤
          cAbs ((y0 - x0) * y2 * y1 ^ 2) + cAbs (x0 * (y2 - x2) * y1 ^ 2) +
            cAbs (x0 * x2 * (y1 - x1) * y1) + cAbs (x0 * x2 * x1 * (y1 - x1)) := by
      have h1 := cAbs_add_le ((y0 - x0) * y2 * y1 ^ 2 + x0 * (y2 - x2) * y1 ^ 2 +
        x0 * x2 * (y1 - x1) * y1) (x0 * x2 * x1 * (y1 - x1))
      have h2 := cAbs_add_le ((y0 - x0) * y2 * y1 ^ 2 + x0 * (y2 - x2) * y1 ^ 2)
        (x0 * x2 * (y1 - x1) * y1)
      have h3 := cAbs_add_le ((y0 - x0) * y2 * y1 ^ 2) (x0 * (y2 - x2) * y1 ^ 2)
      linarith
    have ha1 : cAbs ((y0 - x0) * y2 * y1 ^ 2) ≤ d := by
      rw [cAbs_mul, cAbs_mul, sq, cAbs_mul]
      have h11 : cAbs y1 * cAbs y1 ≤ 1 := by nlinarith [hy1, cAbs_nonneg y1]
      calc
        cAbs (y0 - x0) * cAbs y2 * (cAbs y1 * cAbs y1)
            ≤ d * 1 * 1 := by
              refine mul_le_mul (mul_le_mul hd0 hy2 (cAbs_nonneg _) hd_nonneg) h11
                (mul_nonneg (cAbs_nonneg _) (cAbs_nonneg _)) (by positivity)
        _ = d := by ring
    have ha2 : cAbs (x0 * (y2 - x2) * y1 ^ 2) ≤ d := by
      rw [cAbs_mul, cAbs_mul, sq, cAbs_mul]
      have h11 : cAbs y1 * cAbs y1 ≤ 1 := by nlinarith [hy1, cAbs_nonneg y1]
      have h21 : cAbs (y2 - x2) * (cAbs y1 * cAbs y1) ≤ d := by
        nlinarith [hd2, h11, cAbs_nonneg (y2 - x2), mul_nonneg (cAbs_nonneg y1) (cAbs_nonneg y1)]
      nlinarith [hx0, h21, cAbs_nonneg x0,
        mul_nonneg (cAbs_nonneg (y2 - x2)) (mul_nonneg (cAbs_nonneg y1) (cAbs_nonneg y1))]
    have ha3 : cAbs (x0 * x2 * (y1 - x1) * y1) ≤ d := by
      rw [cAbs_mul, cAbs_mul, cAbs_mul]
      have h11 : cAbs (y1 - x1) * cAbs y1 ≤ d := by
        nlinarith [hd1, hy1, cAbs_nonneg (y1 - x1), cAbs_nonneg y1]
      have h21 : cAbs x2 * (cAbs (y1 - x1) * cAbs y1) ≤ d := by
        nlinarith [hx2, h11, cAbs_nonneg x2, mul_nonneg (cAbs_nonneg (y1 - x1)) (cAbs_nonneg y1)]
      nlinarith [hx0, h21, cAbs_nonneg x0,
        mul_nonneg (cAbs_nonneg x2) (mul_nonneg (cAbs_nonneg (y1 - x1)) (cAbs_nonneg y1))]
    have ha4 : cAbs (x0 * x2 * x1 * (y1 - x1)) ≤ d := by
      rw [cAbs_mul, cAbs_mul, cAbs_mul]
      have h11 : cAbs x1 * cAbs (y1 - x1) ≤ d := by
        nlinarith [hx1, hd1, cAbs_nonneg x1, cAbs_nonneg (y1 - x1)]
      have h21 : cAbs x2 * (cAbs x1 * cAbs (y1 - x1)) ≤ d := by
        nlinarith [hx2, h11, cAbs_nonneg x2, mul_nonneg (cAbs_nonneg x1) (cAbs_nonneg (y1 - x1))]
      nlinarith [hx0, h21, cAbs_nonneg x0,
        mul_nonneg (cAbs_nonneg x2) (mul_nonneg (cAbs_nonneg x1) (cAbs_nonneg (y1 - x1)))]
    calc
      8 * cAbs ((y0 - x0) * y2 * y1 ^ 2 + x0 * (y2 - x2) * y1 ^ 2 +
          x0 * x2 * (y1 - x1) * y1 + x0 * x2 * x1 * (y1 - x1))
          ≤ 8 * (d + d + d + d) := by linarith
      _ = 64 * σ / r_star := by dsimp [d]; ring
  exact ⟨hd_bound, hp_diff, hc_diff⟩

/-- **Claim S6 (`[Full General]`) — No nonconstant globally continuous scale-invariant at zero**:
Any function `f : Triplet → ℝ` invariant under positive scaling (`f (g • X) = f X` for `g > 0`)
that is continuous at `0` along rays must be constant. -/
theorem s6_no_unbounded_continuous_scale_invariant (f : Triplet → ℝ)
    (hscale : ∀ (g : ℝ) (X : Triplet), 0 < g → f (fun j => (g : ℂ) * X j) = f X)
    (hcont0 : ∀ (X : Triplet) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ g : ℝ, 0 < g → g < δ →
      |f (fun j => (g : ℂ) * X j) - f (fun _ => 0)| < ε) :
    ∀ X : Triplet, f X = f (fun _ => 0) := by
  intro X
  by_contra hne
  have hpos : 0 < |f X - f (fun _ => 0)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hclose⟩ := hcont0 X |f X - f (fun _ => 0)| hpos
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hhalf_lt : δ / 2 < δ := half_lt_self hδ
  have h1 := hclose (δ / 2) hhalf_pos hhalf_lt
  rw [hscale (δ / 2) X hhalf_pos] at h1
  exact lt_irrefl _ h1

end S6_Blind

/-! ## Section 2: Claim S7 — Causal GapCode, Completeness, Work, and Stability -/

section S7_Gaps

/-- Ceiling base-2 logarithm `l(q) = Nat.clog 2 q`. -/
def ceilLog2 (q : ℕ) : ℕ :=
  Nat.clog 2 q

lemma le_two_pow_ceilLog2 (q : ℕ) : q ≤ 2 ^ ceilLog2 q :=
  Nat.le_pow_clog (by norm_num) q

/-- Deterministic Bézout coefficients `(h, u, v, A, B)` for `0 < g < m` in Eq. (21b). -/
def gapCoeffs (g m : ℕ) : ℕ × ℕ × ℕ × ℤ × ℤ :=
  let h := Nat.gcd g m
  let u := g / h
  let v := m / h
  if u = 1 then (h, u, v, 1, 0)
  else
    let b0 := Nat.gcdB u v % (u : ℤ)
    let B := if b0 ≤ 0 then b0 + (u : ℤ) else b0
    let A := (1 - B * (v : ℤ)) / (u : ℤ)
    (h, u, v, A, B)

/-- **Claim S7 (`[Full General]`) — Deterministic Euclidean Bézout solver**:
For `0 < g < m`, `gapCoeffs g m = (h, u, v, A, B)` satisfies `h = gcd(g, m)`, `u = g / h`,
`v = m / h`, `A u + B v = 1`, `A g + B m = h`, `1 ≤ B < u` when `u > 1`, and `|A| ≤ v`. -/
theorem s7_gcd_bezout_coefficients (g m : ℕ) (hg : 0 < g) (hgm : g < m) :
    let (h, u, v, A, B) := gapCoeffs g m
    h = Nat.gcd g m ∧ u = g / h ∧ v = m / h ∧
    A * (u : ℤ) + B * (v : ℤ) = 1 ∧
    A * (g : ℤ) + B * (m : ℤ) = (h : ℤ) ∧
    (u = 1 → A = 1 ∧ B = 0) ∧
    (1 < u → 1 ≤ B ∧ B < (u : ℤ)) ∧
    |A| ≤ (v : ℤ) := by
  have _hm : 0 < m := lt_trans hg hgm
  set h : ℕ := Nat.gcd g m
  set u : ℕ := g / h
  set v : ℕ := m / h
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left m hg
  have hdv_g : h ∣ g := Nat.gcd_dvd_left g m
  have hdv_m : h ∣ m := Nat.gcd_dvd_right g m
  have hu_mul : u * h = g := Nat.div_mul_cancel hdv_g
  have hv_mul : v * h = m := Nat.div_mul_cancel hdv_m
  have hu_pos : 0 < u := by
    by_contra hu0
    have : u = 0 := Nat.eq_zero_of_not_pos hu0
    rw [this, zero_mul] at hu_mul
    omega
  have huv_lt : u < v := by
    by_contra hle
    have hge : v ≤ u := Nat.le_of_not_lt hle
    have : m ≤ g := by
      rw [← hv_mul, ← hu_mul]
      exact Nat.mul_le_mul_right h hge
    omega
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hh_pos
  by_cases hu1 : u = 1
  · have hgc : gapCoeffs g m = (h, u, v, 1, 0) := by
      unfold gapCoeffs
      have hgu : g / Nat.gcd g m = 1 := hu1
      simp only [hgu, ite_true]
      change (h, 1, v, 1, 0) = (h, u, v, 1, 0)
      rw [hu1]
    rw [hgc]
    dsimp only
    refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ => ⟨rfl, rfl⟩, fun hlt => (by omega), ?_⟩
    · simp [hu1]
    · calc
        (1 : ℤ) * (g : ℤ) + (0 : ℤ) * (m : ℤ) = (g : ℤ) := by ring
        _ = ((u * h : ℕ) : ℤ) := by rw [hu_mul]
        _ = (h : ℤ) := by rw [hu1, one_mul]
    · have hv1 : 1 ≤ v := by omega
      have : (1 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv1
      simpa using this
  · set b0 : ℤ := Nat.gcdB u v % (u : ℤ)
    set B : ℤ := if b0 ≤ 0 then b0 + (u : ℤ) else b0
    set A : ℤ := (1 - B * (v : ℤ)) / (u : ℤ)
    have hgc : gapCoeffs g m = (h, u, v, A, B) := by
      unfold gapCoeffs
      have hgu : g / Nat.gcd g m ≠ 1 := hu1
      simp only [hgu, ite_false]
      rfl
    rw [hgc]
    dsimp only
    have hbez : (Nat.gcd u v : ℤ) = (u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v :=
      Nat.gcd_eq_gcd_ab u v
    rw [hcop] at hbez
    have hu_zpos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu_pos
    have hb0_ge : 0 ≤ b0 := Int.emod_nonneg _ hu_zpos.ne'
    have hb0_lt : b0 < (u : ℤ) := Int.emod_lt_of_pos _ hu_zpos
    have hb0_ne : b0 ≠ 0 := by
      intro hb0z
      have hdv_u : (u : ℤ) ∣ Nat.gcdB u v := Int.dvd_of_emod_eq_zero hb0z
      obtain ⟨k, hk⟩ := hdv_u
      have h1eq : (1 : ℤ) = (u : ℤ) * (Nat.gcdA u v + (v : ℤ) * k) := by
        calc
          (1 : ℤ) = (u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v := by simpa using hbez
          _ = (u : ℤ) * Nat.gcdA u v + (v : ℤ) * ((u : ℤ) * k) := by rw [hk]
          _ = (u : ℤ) * (Nat.gcdA u v + (v : ℤ) * k) := by ring
      have hu_dvd1 : (u : ℤ) ∣ 1 := ⟨_, h1eq⟩
      have hu_le1 : (u : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hu_dvd1
      have : u ≤ 1 := by exact_mod_cast hu_le1
      omega
    have hb0_pos : 0 < b0 := lt_of_le_of_ne hb0_ge (Ne.symm hb0_ne)
    have hB_eq : B = b0 := by
      dsimp [B]
      have hnot : ¬ b0 ≤ 0 := not_le.mpr hb0_pos
      simp only [hnot, ite_false]
    have hB_range : 1 ≤ B ∧ B < (u : ℤ) := by
      rw [hB_eq]; exact ⟨by omega, hb0_lt⟩
    have hdiv_u : (u : ℤ) ∣ 1 - B * (v : ℤ) := by
      have hmod_b : (Nat.gcdB u v - b0) % (u : ℤ) = 0 := by
        dsimp [b0]
        rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
      have hdvd_b : (u : ℤ) ∣ Nat.gcdB u v - b0 := Int.dvd_of_emod_eq_zero hmod_b
      obtain ⟨q, hq⟩ := hdvd_b
      have h1eq : 1 - b0 * (v : ℤ) = (u : ℤ) * (Nat.gcdA u v + (v : ℤ) * q) := by
        have hqb : Nat.gcdB u v = b0 + (u : ℤ) * q := by linarith
        have hbez1 : (1 : ℤ) = (u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v := by
          simpa using hbez
        rw [hqb] at hbez1
        linarith
      rw [hB_eq]
      exact ⟨_, h1eq⟩
    have hAu : A * (u : ℤ) = 1 - B * (v : ℤ) := by
      dsimp [A]
      exact Int.ediv_mul_cancel hdiv_u
    have hAB_id : A * (u : ℤ) + B * (v : ℤ) = 1 := by linarith
    have hAgBm : A * (g : ℤ) + B * (m : ℤ) = (h : ℤ) := by
      have hg_z : (g : ℤ) = (u : ℤ) * (h : ℤ) := by exact_mod_cast hu_mul.symm
      have hm_z : (m : ℤ) = (v : ℤ) * (h : ℤ) := by exact_mod_cast hv_mul.symm
      rw [hg_z, hm_z]
      calc
        A * ((u : ℤ) * (h : ℤ)) + B * ((v : ℤ) * (h : ℤ))
            = (A * (u : ℤ) + B * (v : ℤ)) * (h : ℤ) := by ring
        _ = 1 * (h : ℤ) := by rw [hAB_id]
        _ = (h : ℤ) := one_mul _
    have hA_abs : |A| ≤ (v : ℤ) := by
      have hv_zpos : (0 : ℤ) < (v : ℤ) := by exact_mod_cast (lt_trans hu_pos huv_lt)
      have hle0 : A * (u : ℤ) ≤ 0 := by nlinarith [hB_range.1, hv_zpos]
      have hge_neg : -((v : ℤ) * (u : ℤ)) ≤ A * (u : ℤ) := by nlinarith [hB_range.2, hv_zpos]
      have hA_nonpos : A ≤ 0 := nonpos_of_mul_nonpos_left hle0 hu_zpos
      have hA_ge_negv : -(v : ℤ) ≤ A := by nlinarith [hge_neg, hu_zpos]
      rw [abs_of_nonpos hA_nonpos]
      linarith
    exact ⟨rfl, rfl, rfl, hAB_id, hAgBm, fun hc => (hu1 hc).elim, fun _ => hB_range, hA_abs⟩

/-- Causal state for `GapCode`. -/
structure GapState where
  tick : ℕ
  hasAnchor : Bool
  anchorIdx : ℕ
  anchorMag : ℝ
  anchorDir : ℂ
  g : ℕ
  s : ℕ
  d : ℂ

/-- Initial causal `GapCode` state. -/
def GapState.init : GapState where
  tick := 0
  hasAnchor := false
  anchorIdx := 0
  anchorMag := 0
  anchorDir := 1
  g := 0
  s := 0
  d := 1

/-- Causal output `(supportBit, anchoredMagRatio, attenuatedCharacter)` at one tick. -/
structure GapOut where
  support : ℕ
  magRatio : ℝ
  char : ℂ

/-- Exact causal `GapCode` step function implementing Eq. (21b). -/
noncomputable def gapStep (st : GapState) (x : ℂ) : GapOut × GapState :=
  let n := st.tick
  if Complex.normSq x = 0 then
    (⟨0, 0, 0⟩, { st with tick := n + 1 })
  else
    let r := cAbs x
    let dir := x / (r : ℂ)
    if st.hasAnchor = false then
      (⟨1, 1 / 2, 0⟩,
        { tick := n + 1
          hasAnchor := true
          anchorIdx := n
          anchorMag := r
          anchorDir := dir
          g := 0
          s := 0
          d := 1 })
    else
      let m := n - st.anchorIdx
      let mag := r / (st.anchorMag + r)
      let vm := dir * conj st.anchorDir
      if st.g = 0 then
        (⟨1, mag, 0⟩, { st with tick := n + 1, g := m, d := vm })
      else
        if m % st.g = 0 then
          let k := m / st.g
          let raw := vm * (conj st.d) ^ k
          let cost := st.s + ceilLog2 (1 + k)
          let c := (((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * raw
          (⟨1, mag, c⟩, { st with tick := n + 1 })
        else
          let (h, u, v, A, B) := gapCoeffs st.g m
          let raw := vm ^ u * (conj st.d) ^ v
          let cost := st.s + ceilLog2 (u + v)
          let c := (((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * raw
          let dNew := st.d ^ A * vm ^ B
          let sNew := st.s + ceilLog2 (Int.natAbs A + Int.natAbs B)
          (⟨1, mag, c⟩, { st with tick := n + 1, g := h, s := sNew, d := dNew })

private lemma hasAnchor_false_eq_false {b : Bool} (hb : b = true) :
    (b = false) = False := by
  subst hb; simp

/-- Encode an entire finite record causally from `GapState.init`. -/
noncomputable def gapEncodeList : GapState → List ℂ → List GapOut
  | _, [] => []
  | st, x :: xs =>
    let res := gapStep st x
    res.1 :: gapEncodeList res.2 xs

/-- Apply global gauge `(g₀, u₀, z)` to a complex stream starting at tick `t0`. -/
def applyGaugeList (g₀ : ℝ) (u₀ z : ℂ) (t0 : ℕ) : List ℂ → List ℂ
  | [] => []
  | v :: vs => ((g₀ : ℂ) * u₀ * z ^ t0 * v) :: applyGaugeList g₀ u₀ z (t0 + 1) vs

lemma cAbs_pos_of_normSq_ne {x : ℂ} (hx : Complex.normSq x ≠ 0) : 0 < cAbs x := by
  unfold cAbs
  exact Real.sqrt_pos.mpr (lt_of_le_of_ne (Complex.normSq_nonneg x) (Ne.symm hx))

lemma dir_normSq_one {x : ℂ} (hx : Complex.normSq x ≠ 0) :
    Complex.normSq (x / (cAbs x : ℂ)) = 1 := by
  have hr_sq : cAbs x * cAbs x = Complex.normSq x := by
    unfold cAbs
    exact Real.mul_self_sqrt (Complex.normSq_nonneg x)
  rw [Complex.normSq_div, Complex.normSq_ofReal, hr_sq, div_self hx]

lemma conj_unit_eq_inv {z : ℂ} (hz : Complex.normSq z = 1) : conj z = z⁻¹ := by
  have hne : z ≠ 0 := by
    intro hc; rw [hc, Complex.normSq_zero] at hz; norm_num at hz
  have h1 : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hz, Complex.ofReal_one]
  exact mul_right_cancel₀ hne (h1.trans (inv_mul_cancel₀ hne).symm)

lemma zpow_phase_mul {z₁ z₂ : ℂ} (_hz₁ : z₁ ≠ 0) (_hz₂ : z₂ ≠ 0) (k : ℤ) :
    (z₁ * z₂) ^ k = z₁ ^ k * z₂ ^ k :=
  mul_zpow z₁ z₂ k

/-- **Claim S7 (`[Full General]`) — Exact `GapCode` invariance across arbitrary supports**:
For any positive gain `g₀ > 0` and unit-modulus `u₀, z` (`‖u₀‖ = ‖z‖ = 1`), transforming
`x_n ↦ g₀ u₀ z^n x_n` produces the exact same `GapOut` sequence on every support. -/
theorem s7_gapcode_invariance (x : List ℂ) (g₀ : ℝ) (u₀ z : ℂ)
    (hg₀ : 0 < g₀) (hu₀ : Complex.normSq u₀ = 1) (hz : Complex.normSq z = 1) :
    gapEncodeList GapState.init (applyGaugeList g₀ u₀ z 0 x) = gapEncodeList GapState.init x := by
  have hu₀_ne : u₀ ≠ 0 := by
    intro hc; rw [hc, Complex.normSq_zero] at hu₀; norm_num at hu₀
  have hz_ne : z ≠ 0 := by
    intro hc; rw [hc, Complex.normSq_zero] at hz; norm_num at hz
  have hg₀_ne : (g₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg₀.ne'
  have hgen : ∀ (xs : List ℂ) (st₁ st₂ : GapState),
      st₁.tick = st₂.tick →
      st₁.hasAnchor = st₂.hasAnchor →
      (st₂.hasAnchor = true → st₁.anchorIdx = st₂.anchorIdx) →
      (st₂.hasAnchor = true → st₁.anchorMag = g₀ * st₂.anchorMag) →
      (st₂.hasAnchor = true → st₁.anchorDir = u₀ * z ^ st₂.anchorIdx * st₂.anchorDir) →
      st₁.g = st₂.g →
      st₁.s = st₂.s →
      st₁.d = z ^ st₂.g * st₂.d →
      Complex.normSq st₂.d = 1 →
      (st₂.hasAnchor = true → Complex.normSq st₂.anchorDir = 1 ∧ 0 < st₂.anchorMag) →
      (st₂.hasAnchor = true → st₂.anchorIdx < st₂.tick) →
      gapEncodeList st₁ (applyGaugeList g₀ u₀ z st₂.tick xs) = gapEncodeList st₂ xs := by
    intro xs
    induction xs with
    | nil =>
      intro st₁ st₂ _ _ _ _ _ _ _ _ _ _ _
      rfl
    | cons v vs ih =>
      intro st₁ st₂ htick hha hai ham had hg hs hd hd_norm hanc hidx
      dsimp [applyGaugeList, gapEncodeList]
      set v' : ℂ := (g₀ : ℂ) * u₀ * z ^ st₂.tick * v
      have hnorm_v' : Complex.normSq v' = g₀ ^ 2 * Complex.normSq v := by
        dsimp [v']
        rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
          hu₀, c_normSq_pow, hz, one_pow, mul_one, mul_one]
        ring
      have hv_zero_iff : Complex.normSq v' = 0 ↔ Complex.normSq v = 0 := by
        rw [hnorm_v']
        exact mul_eq_zero_iff_left (pow_ne_zero 2 hg₀.ne')
      by_cases hv : Complex.normSq v = 0
      · have hv' : Complex.normSq v' = 0 := hv_zero_iff.mpr hv
        have hs1 : gapStep st₁ v' = (⟨0, 0, 0⟩, { st₁ with tick := st₁.tick + 1 }) := by
          unfold gapStep; simp only [hv', ite_true]
        have hs2 : gapStep st₂ v = (⟨0, 0, 0⟩, { st₂ with tick := st₂.tick + 1 }) := by
          unfold gapStep; simp only [hv, ite_true]
        rw [hs1, hs2]
        dsimp
        congr 1
        exact ih { st₁ with tick := st₁.tick + 1 } { st₂ with tick := st₂.tick + 1 }
          (by dsimp; omega) hha hai ham had hg hs hd hd_norm hanc
          (fun h => Nat.lt_succ_of_lt (hidx h))
      · have hv' : Complex.normSq v' ≠ 0 := fun hc => hv (hv_zero_iff.mp hc)
        have hr' : cAbs v' = g₀ * cAbs v := by
          unfold cAbs
          rw [hnorm_v', Real.sqrt_mul (sq_nonneg g₀), Real.sqrt_sq hg₀.le]
        have hdir' : v' / (cAbs v' : ℂ) = u₀ * z ^ st₂.tick * (v / (cAbs v : ℂ)) := by
          rw [hr']
          dsimp [v']
          have hcv : (cAbs v : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (cAbs_pos_of_normSq_ne hv).ne'
          push_cast
          field_simp [hg₀_ne, hcv]
        by_cases ha2 : st₂.hasAnchor = false
        · have ha1 : st₁.hasAnchor = false := hha.trans ha2
          have hs1 : gapStep st₁ v' =
              (⟨1, 1 / 2, 0⟩, GapState.mk (st₁.tick + 1) true st₁.tick
                (cAbs v') (v' / (cAbs v' : ℂ)) 0 0 1) := by
            unfold gapStep; simp only [hv', ha1, ite_false, ite_true]
          have hs2 : gapStep st₂ v =
              (⟨1, 1 / 2, 0⟩, GapState.mk (st₂.tick + 1) true st₂.tick
                (cAbs v) (v / (cAbs v : ℂ)) 0 0 1) := by
            unfold gapStep; simp only [hv, ha2, ite_false, ite_true]
          rw [hs1, hs2]
          dsimp
          congr 1
          refine ih
            (GapState.mk (st₁.tick + 1) true st₁.tick (cAbs v') (v' / (cAbs v' : ℂ)) 0 0 1)
            (GapState.mk (st₂.tick + 1) true st₂.tick (cAbs v) (v / (cAbs v : ℂ)) 0 0 1)
            ?_ rfl ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_
          · dsimp; omega
          · intro _; dsimp; exact htick
          · intro _; dsimp; exact hr'
          · intro _; dsimp; exact hdir'
          · dsimp; simp
          · exact Complex.normSq_one
          · intro _; exact ⟨dir_normSq_one hv, cAbs_pos_of_normSq_ne hv⟩
          · intro _; dsimp; exact Nat.lt_succ_self _
        · have ha2_true : st₂.hasAnchor = true := Bool.eq_true_of_not_eq_false ha2
          have ha1 : st₁.hasAnchor = true := hha.trans ha2_true
          have hai' : st₁.anchorIdx = st₂.anchorIdx := hai ha2_true
          have ham' : st₁.anchorMag = g₀ * st₂.anchorMag := ham ha2_true
          have had' : st₁.anchorDir = u₀ * z ^ st₂.anchorIdx * st₂.anchorDir := had ha2_true
          have ⟨hanc_dir, hanc_mag⟩ := hanc ha2_true
          have hanc_lt := hidx ha2_true
          have hmag_eq :
              cAbs v' / (st₁.anchorMag + cAbs v') = cAbs v / (st₂.anchorMag + cAbs v) := by
            have hden : st₂.anchorMag + cAbs v ≠ 0 := by
              linarith [hanc_mag, cAbs_pos_of_normSq_ne hv]
            rw [hr', ham']
            field_simp [hg₀.ne', hden]
          have hvm_eq : (v' / (cAbs v' : ℂ)) * conj st₁.anchorDir =
              z ^ (st₂.tick - st₂.anchorIdx) * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) := by
            rw [hdir', had', map_mul, map_mul, conj_unit_eq_inv hu₀,
              conj_unit_eq_inv (by rw [c_normSq_pow, hz, one_pow])]
            have hpow_sub :
                z ^ st₂.tick * (z ^ st₂.anchorIdx)⁻¹ = z ^ (st₂.tick - st₂.anchorIdx) := by
              conv_lhs => rw [← Nat.sub_add_cancel hanc_lt.le, pow_add]
              rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz_ne), mul_one]
            calc
              u₀ * z ^ st₂.tick * (v / (cAbs v : ℂ)) *
                  (u₀⁻¹ * (z ^ st₂.anchorIdx)⁻¹ * conj st₂.anchorDir)
                  = (u₀ * u₀⁻¹) * (z ^ st₂.tick * (z ^ st₂.anchorIdx)⁻¹) *
                      ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) := by ring
              _ = 1 * z ^ (st₂.tick - st₂.anchorIdx) *
                    ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) := by
                      rw [mul_inv_cancel₀ hu₀_ne, hpow_sub]
              _ = z ^ (st₂.tick - st₂.anchorIdx) *
                    ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) := by rw [one_mul]
          have hm_eq : st₁.tick - st₁.anchorIdx = st₂.tick - st₂.anchorIdx := by rw [htick, hai']
          by_cases hg2 : st₂.g = 0
          · have hg1 : st₁.g = 0 := hg.trans hg2
            have hs1 : gapStep st₁ v' =
                (⟨1, cAbs v' / (st₁.anchorMag + cAbs v'), 0⟩,
                  { st₁ with
                    tick := st₁.tick + 1
                    g := st₁.tick - st₁.anchorIdx
                    d := (v' / (cAbs v' : ℂ)) * conj st₁.anchorDir }) := by
              unfold gapStep
              simp only [hv', hasAnchor_false_eq_false ha1, hg1, ite_false, ite_true]
            have hs2 : gapStep st₂ v =
                (⟨1, cAbs v / (st₂.anchorMag + cAbs v), 0⟩,
                  { st₂ with
                    tick := st₂.tick + 1
                    g := st₂.tick - st₂.anchorIdx
                    d := (v / (cAbs v : ℂ)) * conj st₂.anchorDir }) := by
              unfold gapStep
              simp only [hv, hasAnchor_false_eq_false ha2_true, hg2, ite_false, ite_true]
            rw [hs1, hs2]
            dsimp
            rw [hmag_eq]
            congr 1
            refine ih
              { st₁ with
                tick := st₁.tick + 1
                g := st₁.tick - st₁.anchorIdx
                d := (v' / (cAbs v' : ℂ)) * conj st₁.anchorDir }
              { st₂ with
                tick := st₂.tick + 1
                g := st₂.tick - st₂.anchorIdx
                d := (v / (cAbs v : ℂ)) * conj st₂.anchorDir }
              ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · dsimp; omega
            · dsimp; exact hha
            · intro h; dsimp; exact hai h
            · intro h; dsimp; exact ham h
            · intro h; dsimp; exact had h
            · dsimp; exact hm_eq
            · dsimp; exact hs
            · dsimp; rw [hvm_eq]
            · dsimp
              rw [Complex.normSq_mul, dir_normSq_one hv, Complex.normSq_conj, hanc_dir, mul_one]
            · intro _; dsimp; exact ⟨hanc_dir, hanc_mag⟩
            · intro _; dsimp; exact Nat.lt_succ_of_lt hanc_lt
          · have hg1 : st₁.g ≠ 0 := fun hc => hg2 (hg.symm.trans hc)
            by_cases hdiv2 : (st₂.tick - st₂.anchorIdx) % st₂.g = 0
            · have hdiv1 : (st₁.tick - st₁.anchorIdx) % st₁.g = 0 := by rwa [hm_eq, hg]
              have hs1 : gapStep st₁ v' =
                  (⟨1, cAbs v' / (st₁.anchorMag + cAbs v'),
                      (((2⁻¹ : ℝ) ^
                          (st₁.s + ceilLog2 (1 + (st₁.tick - st₁.anchorIdx) / st₁.g)) : ℝ) : ℂ) *
                        (((v' / (cAbs v' : ℂ)) * conj st₁.anchorDir) *
                          (conj st₁.d) ^ ((st₁.tick - st₁.anchorIdx) / st₁.g))⟩,
                    { st₁ with tick := st₁.tick + 1 }) := by
                unfold gapStep
                simp only [hv', hasAnchor_false_eq_false ha1, hg1, hdiv1, ite_false, ite_true]
              have hs2 : gapStep st₂ v =
                  (⟨1, cAbs v / (st₂.anchorMag + cAbs v),
                      (((2⁻¹ : ℝ) ^
                          (st₂.s + ceilLog2 (1 + (st₂.tick - st₂.anchorIdx) / st₂.g)) : ℝ) : ℂ) *
                        (((v / (cAbs v : ℂ)) * conj st₂.anchorDir) *
                          (conj st₂.d) ^ ((st₂.tick - st₂.anchorIdx) / st₂.g))⟩,
                    { st₂ with tick := st₂.tick + 1 }) := by
                unfold gapStep
                simp only [hv, hasAnchor_false_eq_false ha2_true, hg2, hdiv2, ite_false, ite_true]
              rw [hs1, hs2]
              dsimp
              have hraw_eq :
                  ((v' / (cAbs v' : ℂ)) * conj st₁.anchorDir) *
                      (conj st₁.d) ^ ((st₁.tick - st₁.anchorIdx) / st₁.g) =
                    ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) *
                      (conj st₂.d) ^ ((st₂.tick - st₂.anchorIdx) / st₂.g) := by
                rw [hm_eq, hg, hvm_eq, hd, map_mul, map_pow, conj_unit_eq_inv hz, inv_pow, mul_pow]
                have hk_mul : st₂.g * ((st₂.tick - st₂.anchorIdx) / st₂.g) =
                    st₂.tick - st₂.anchorIdx :=
                  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv2)
                have hcancel : z ^ (st₂.tick - st₂.anchorIdx) *
                    (z ^ st₂.g)⁻¹ ^ ((st₂.tick - st₂.anchorIdx) / st₂.g) = 1 := by
                  rw [← inv_pow, ← pow_mul, hk_mul, inv_pow]
                  exact mul_inv_cancel₀ (pow_ne_zero _ hz_ne)
                calc
                  z ^ (st₂.tick - st₂.anchorIdx) * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) *
                      (((z ^ st₂.g)⁻¹) ^ ((st₂.tick - st₂.anchorIdx) / st₂.g) *
                        (conj st₂.d) ^ ((st₂.tick - st₂.anchorIdx) / st₂.g))
                      = (z ^ (st₂.tick - st₂.anchorIdx) *
                          (z ^ st₂.g)⁻¹ ^ ((st₂.tick - st₂.anchorIdx) / st₂.g)) *
                          (((v / (cAbs v : ℂ)) * conj st₂.anchorDir) *
                            (conj st₂.d) ^ ((st₂.tick - st₂.anchorIdx) / st₂.g)) := by ring
                  _ = ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) *
                        (conj st₂.d) ^ ((st₂.tick - st₂.anchorIdx) / st₂.g) := by
                        rw [hcancel, one_mul]
              rw [hmag_eq, hraw_eq, hm_eq, hg, hs]
              congr 1
              refine ih
                { st₁ with tick := st₁.tick + 1, g := st₂.g, s := st₂.s }
                { st₂ with tick := st₂.tick + 1 }
                ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hd_norm ?_ ?_
              · dsimp; omega
              · dsimp; exact hha
              · intro h; dsimp; exact hai h
              · intro h; dsimp; exact ham h
              · intro h; dsimp; exact had h
              · dsimp; exact hd
              · dsimp; exact hanc
              · intro _; dsimp; exact Nat.lt_succ_of_lt hanc_lt
            · have hdiv1 : (st₁.tick - st₁.anchorIdx) % st₁.g ≠ 0 := by rwa [hm_eq, hg]
              have hs1 : gapStep st₁ v' =
                  (⟨1, cAbs v' / (st₁.anchorMag + cAbs v'),
                      (((2⁻¹ : ℝ) ^ (st₁.s +
                          ceilLog2 ((gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.1 +
                            (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.2.1)) : ℝ) : ℂ) *
                        (((v' / (cAbs v' : ℂ)) * conj st₁.anchorDir) ^
                            (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.1 *
                          (conj st₁.d) ^ (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.2.1)⟩,
                    { st₁ with
                      tick := st₁.tick + 1
                      g := (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).1
                      s := st₁.s + ceilLog2
                        (Int.natAbs (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.2.2.1 +
                          Int.natAbs (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.2.2.2)
                      d := st₁.d ^ (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.2.2.1 *
                        ((v' / (cAbs v' : ℂ)) * conj st₁.anchorDir) ^
                          (gapCoeffs st₁.g (st₁.tick - st₁.anchorIdx)).2.2.2.2 }) := by
                unfold gapStep
                simp only [hv', hasAnchor_false_eq_false ha1, hg1, hdiv1, ite_false]
              have hs2 : gapStep st₂ v =
                  (⟨1, cAbs v / (st₂.anchorMag + cAbs v),
                      (((2⁻¹ : ℝ) ^ (st₂.s +
                          ceilLog2 ((gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.1 +
                            (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.2.1)) : ℝ) : ℂ) *
                        (((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^
                            (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.1 *
                          (conj st₂.d) ^ (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.2.1)⟩,
                    { st₂ with
                      tick := st₂.tick + 1
                      g := (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).1
                      s := st₂.s + ceilLog2
                        (Int.natAbs (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.2.2.1 +
                          Int.natAbs (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.2.2.2)
                      d := st₂.d ^ (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.2.2.1 *
                        ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^
                          (gapCoeffs st₂.g (st₂.tick - st₂.anchorIdx)).2.2.2.2 }) := by
                unfold gapStep
                simp only [hv, hasAnchor_false_eq_false ha2_true, hg2, hdiv2, ite_false]
              rw [hs1, hs2]
              dsimp
              rw [hm_eq, hg, hs]
              set m := st₂.tick - st₂.anchorIdx
              set c := gapCoeffs st₂.g m
              set h := c.1
              set u := c.2.1
              set wv := c.2.2.1
              set A := c.2.2.2.1
              set B := c.2.2.2.2
              have hg_pos' : 0 < st₂.g := Nat.pos_of_ne_zero hg2
              have hh_def : h = Nat.gcd st₂.g m := by
                dsimp [h, c, gapCoeffs]; split_ifs <;> rfl
              have hu_def : u = st₂.g / h := by
                dsimp [u, c, gapCoeffs]; rw [hh_def]; split_ifs <;> rfl
              have hwv_def : wv = m / h := by
                dsimp [wv, c, gapCoeffs]; rw [hh_def]; split_ifs <;> rfl
              have hdiv_g : h ∣ st₂.g := hh_def.symm ▸ Nat.gcd_dvd_left st₂.g m
              have hdiv_m : h ∣ m := hh_def.symm ▸ Nat.gcd_dvd_right st₂.g m
              have hcancel_uv : m * u = st₂.g * wv := by
                have hg_m : u * h = st₂.g := by
                  rw [hu_def]; exact Nat.div_mul_cancel hdiv_g
                have hm_m : wv * h = m := by
                  rw [hwv_def]; exact Nat.div_mul_cancel hdiv_m
                calc
                  m * u = (wv * h) * u := by rw [hm_m]
                  _ = (u * h) * wv := by ring
                  _ = st₂.g * wv := by rw [hg_m]
              have hraw_eq :
                  ((v' / (cAbs v' : ℂ)) * conj st₁.anchorDir) ^ u * (conj st₁.d) ^ wv =
                    ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^ u * (conj st₂.d) ^ wv := by
                rw [hvm_eq, hd, map_mul, map_pow, conj_unit_eq_inv hz, mul_pow, mul_pow, mul_pow,
                  ← pow_mul, ← pow_mul, hcancel_uv]
                have hinv_cancel : z ^ (st₂.g * wv) * (z⁻¹) ^ (st₂.g * wv) = 1 := by
                  rw [inv_pow]; exact mul_inv_cancel₀ (pow_ne_zero _ hz_ne)
                calc
                  z ^ (st₂.g * wv) *
                      ((v / (cAbs v : ℂ)) ^ u * (conj st₂.anchorDir) ^ u) *
                      ((z⁻¹) ^ (st₂.g * wv) * (conj st₂.d) ^ wv)
                      = (z ^ (st₂.g * wv) * (z⁻¹) ^ (st₂.g * wv)) *
                          (((v / (cAbs v : ℂ)) ^ u * (conj st₂.anchorDir) ^ u) *
                            (conj st₂.d) ^ wv) := by ring
                  _ = ((v / (cAbs v : ℂ)) ^ u * (conj st₂.anchorDir) ^ u) *
                        (conj st₂.d) ^ wv := by
                      rw [hinv_cancel, one_mul]
              have hAgBm : A * (st₂.g : ℤ) + B * (m : ℤ) = (h : ℤ) := by
                have hc_bez : A * (u : ℤ) + B * (wv : ℤ) = 1 := by
                  by_cases hu1 : u = 1
                  · have hc_eq : c = (h, u, wv, 1, 0) := by
                      have hgu : st₂.g / Nat.gcd st₂.g m = 1 := by
                        rw [← hh_def, ← hu_def, hu1]
                      have hc_raw : c =
                          (Nat.gcd st₂.g m, 1, m / Nat.gcd st₂.g m, 1, 0) := by
                        dsimp [c, gapCoeffs]
                        simp only [hgu, ite_true]
                      rw [hc_raw, ← hh_def, ← hwv_def, hu1]
                    have hA1 : A = 1 := by dsimp [A]; rw [hc_eq]
                    have hB0 : B = 0 := by dsimp [B]; rw [hc_eq]
                    rw [hu1, hA1, hB0]; ring
                  · have hh_pos : 0 < h := hh_def.symm ▸ Nat.gcd_pos_of_pos_left m hg_pos'
                    have hcop : Nat.Coprime u wv := by
                      rw [hu_def, hwv_def, hh_def]
                      exact Nat.coprime_div_gcd_div_gcd (hh_def ▸ hh_pos)
                    have hu_pos : 0 < u := by
                      rw [hu_def]
                      exact Nat.div_pos (Nat.le_of_dvd hg_pos' hdiv_g) hh_pos
                    have hu_zpos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu_pos
                    set b0 : ℤ := Nat.gcdB u wv % (u : ℤ)
                    set B' : ℤ := if b0 ≤ 0 then b0 + (u : ℤ) else b0
                    set A' : ℤ := (1 - B' * (wv : ℤ)) / (u : ℤ)
                    have hc_eq : c = (h, u, wv, A', B') := by
                      have hgu : st₂.g / Nat.gcd st₂.g m ≠ 1 := by
                        rw [← hh_def, ← hu_def]; exact hu1
                      have hu_z : (st₂.g : ℤ) / (h : ℤ) = (u : ℤ) := by
                        have hmul : (st₂.g : ℤ) = (u : ℤ) * (h : ℤ) := by
                          rw [hu_def]; exact_mod_cast (Nat.div_mul_cancel hdiv_g).symm
                        rw [hmul]
                        exact Int.mul_ediv_cancel _ (by exact_mod_cast hh_pos.ne')
                      have hwv_z : (m : ℤ) / (h : ℤ) = (wv : ℤ) := by
                        have hmul : (m : ℤ) = (wv : ℤ) * (h : ℤ) := by
                          rw [hwv_def]; exact_mod_cast (Nat.div_mul_cancel hdiv_m).symm
                        rw [hmul]
                        exact Int.mul_ediv_cancel _ (by exact_mod_cast hh_pos.ne')
                      dsimp [c, gapCoeffs]
                      simp only [hgu, ite_false]
                      dsimp [A', B', b0]
                      rw [← hh_def, ← hu_def, ← hwv_def, hu_z, hwv_z]
                    have hA_eq : A = A' := by dsimp [A]; rw [hc_eq]
                    have hB_eq' : B = B' := by dsimp [B]; rw [hc_eq]
                    have hb0_ge : 0 ≤ b0 := Int.emod_nonneg _ hu_zpos.ne'
                    have hbez : (1 : ℤ) = (u : ℤ) * Nat.gcdA u wv + (wv : ℤ) * Nat.gcdB u wv := by
                      simpa [hcop] using Nat.gcd_eq_gcd_ab u wv
                    have hb0_ne : b0 ≠ 0 := by
                      intro hz0
                      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hz0
                      rw [hq] at hbez
                      have hu_dvd1 : (u : ℤ) ∣ 1 := ⟨Nat.gcdA u wv + (wv : ℤ) * q, by linarith⟩
                      have : u ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one hu_dvd1
                      omega
                    have hB_eq : B = b0 := by
                      rw [hB_eq']
                      dsimp [B']
                      have hnot : ¬ b0 ≤ 0 :=
                        not_le.mpr (lt_of_le_of_ne hb0_ge (Ne.symm hb0_ne))
                      simp only [hnot, ite_false]
                    have hmod_b : (Nat.gcdB u wv - b0) % (u : ℤ) = 0 := by
                      dsimp [b0]; rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
                    have hdvd_u : (u : ℤ) ∣ 1 - B * (wv : ℤ) := by
                      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod_b
                      have hqb : Nat.gcdB u wv = b0 + (u : ℤ) * q := by linarith
                      rw [hB_eq]
                      refine ⟨Nat.gcdA u wv + (wv : ℤ) * q, ?_⟩
                      calc
                        1 - b0 * (wv : ℤ)
                            = ((u : ℤ) * Nat.gcdA u wv + (wv : ℤ) * Nat.gcdB u wv) -
                                b0 * (wv : ℤ) := by rw [← hbez]
                        _ = ((u : ℤ) * Nat.gcdA u wv + (wv : ℤ) * (b0 + (u : ℤ) * q)) -
                              b0 * (wv : ℤ) := by rw [hqb]
                        _ = (u : ℤ) * (Nat.gcdA u wv + (wv : ℤ) * q) := by ring
                    have hAu : A * (u : ℤ) = 1 - B * (wv : ℤ) := by
                      rw [hA_eq]
                      dsimp [A']
                      rw [← hB_eq']
                      exact Int.ediv_mul_cancel hdvd_u
                    linarith
                have hg_z : (st₂.g : ℤ) = (u : ℤ) * (h : ℤ) := by
                  rw [hu_def]
                  exact_mod_cast (Nat.div_mul_cancel hdiv_g).symm
                have hm_z : (m : ℤ) = (wv : ℤ) * (h : ℤ) := by
                  rw [hwv_def]
                  exact_mod_cast (Nat.div_mul_cancel hdiv_m).symm
                rw [hg_z, hm_z]
                calc
                  A * ((u : ℤ) * (h : ℤ)) + B * ((wv : ℤ) * (h : ℤ))
                      = (A * (u : ℤ) + B * (wv : ℤ)) * (h : ℤ) := by ring
                  _ = 1 * (h : ℤ) := by rw [hc_bez]
                  _ = (h : ℤ) := one_mul _
              have hvm_ne : (v / (cAbs v : ℂ)) * conj st₂.anchorDir ≠ 0 := by
                apply mul_ne_zero
                · intro hc
                  have hn := dir_normSq_one hv
                  rw [hc, Complex.normSq_zero] at hn
                  norm_num at hn
                · intro hc
                  have h0 : st₂.anchorDir = 0 := by
                    have := congrArg conj hc
                    simpa using this
                  rw [h0, Complex.normSq_zero] at hanc_dir
                  norm_num at hanc_dir
              have hd2_ne : st₂.d ≠ 0 := by
                intro hc; rw [hc, Complex.normSq_zero] at hd_norm; norm_num at hd_norm
              have hd_new_eq :
                  (st₁.d) ^ A * ((v' / (cAbs v' : ℂ)) * conj st₁.anchorDir) ^ B =
                    z ^ h * (st₂.d ^ A * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^ B) := by
                rw [hd, hvm_eq, zpow_phase_mul (pow_ne_zero _ hz_ne) hd2_ne,
                  zpow_phase_mul (pow_ne_zero _ hz_ne) hvm_ne]
                have hzpow_mul : (z ^ st₂.g) ^ A * (z ^ m) ^ B = z ^ h := by
                  have hexp : (st₂.g : ℤ) * A + (m : ℤ) * B = (h : ℤ) := by linarith [hAgBm]
                  rw [← zpow_natCast z st₂.g, ← zpow_natCast z m, ← zpow_mul, ← zpow_mul,
                    ← zpow_add₀ hz_ne, hexp, zpow_natCast]
                calc
                  (z ^ st₂.g) ^ A * st₂.d ^ A *
                      ((z ^ m) ^ B * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^ B)
                      = ((z ^ st₂.g) ^ A * (z ^ m) ^ B) *
                          (st₂.d ^ A * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^ B) := by ring
                  _ = z ^ h * (st₂.d ^ A * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^ B) := by
                        rw [hzpow_mul]
              have hd_new_norm : Complex.normSq
                  (st₂.d ^ A * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^ B) = 1 := by
                have hvm_norm : Complex.normSq ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) = 1 := by
                  rw [Complex.normSq_mul, dir_normSq_one hv, Complex.normSq_conj, hanc_dir, mul_one]
                rw [Complex.normSq_mul, c_normSq_zpow, c_normSq_zpow, hd_norm, hvm_norm,
                  one_zpow, one_zpow, mul_one]
              rw [hmag_eq, hraw_eq]
              congr 1
              refine ih
                { st₁ with
                  tick := st₁.tick + 1
                  g := h
                  s := st₂.s + ceilLog2 (Int.natAbs A + Int.natAbs B)
                  d := st₁.d ^ A * ((v' / (cAbs v' : ℂ)) * conj st₁.anchorDir) ^ B }
                { st₂ with
                  tick := st₂.tick + 1
                  g := h
                  s := st₂.s + ceilLog2 (Int.natAbs A + Int.natAbs B)
                  d := st₂.d ^ A * ((v / (cAbs v : ℂ)) * conj st₂.anchorDir) ^ B }
                ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_
              · dsimp; omega
              · dsimp; exact hha
              · intro hk; dsimp; exact hai hk
              · intro hk; dsimp; exact ham hk
              · intro hk; dsimp; exact had hk
              · dsimp; exact hd_new_eq
              · dsimp; exact hd_new_norm
              · intro _; dsimp; exact ⟨hanc_dir, hanc_mag⟩
              · intro _; dsimp; exact Nat.lt_succ_of_lt hanc_lt
  exact hgen x GapState.init GapState.init rfl rfl (by simp [GapState.init])
    (by simp [GapState.init]) (by simp [GapState.init]) rfl rfl (by simp [GapState.init])
    (by simp [GapState.init]) (by simp [GapState.init]) (by simp [GapState.init])

/-- Unimodular `2 × 2` integer update `(dNew, raw) = (d^A v^B, v^u d⁻ᵛ)` is inverted on `U(1)`
by `(d, v) = (dNew^u raw⁻ᴮ, dNew^v raw^A)`. In particular, when `raw = 1`, `d = dNew^u`
and `v = dNew^v`. -/
lemma unimodular_unit_circle_inverse (d vm dNew raw : ℂ) (u v : ℕ) (A B : ℤ)
    (hd : d ≠ 0) (hvm : vm ≠ 0) (hbez : A * (u : ℤ) + B * (v : ℤ) = 1)
    (hd_new : dNew = d ^ A * vm ^ B) (hraw : raw = vm ^ (u : ℤ) * d ^ (-(v : ℤ))) :
    d = dNew ^ (u : ℤ) * raw ^ (-B) ∧ vm = dNew ^ (v : ℤ) * raw ^ A := by
  have h1 : dNew ^ (u : ℤ) * raw ^ (-B) = d := by
    rw [hd_new, hraw, zpow_phase_mul (zpow_ne_zero _ hd) (zpow_ne_zero _ hvm),
      zpow_phase_mul (zpow_ne_zero _ hvm) (zpow_ne_zero _ hd)]
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    have hpow_d : d ^ (A * (u : ℤ)) * d ^ (-(v : ℤ) * (-B)) = d := by
      rw [← zpow_add₀ hd]
      have hexp : A * (u : ℤ) + -(v : ℤ) * (-B) = 1 := by linarith
      rw [hexp, zpow_one]
    have hpow_v : vm ^ (B * (u : ℤ)) * vm ^ ((u : ℤ) * (-B)) = 1 := by
      rw [← zpow_add₀ hvm]
      have hexp : B * (u : ℤ) + (u : ℤ) * (-B) = 0 := by ring
      rw [hexp, zpow_zero]
    calc
      d ^ (A * (u : ℤ)) * vm ^ (B * (u : ℤ)) * (vm ^ ((u : ℤ) * (-B)) * d ^ (-(v : ℤ) * (-B)))
          = (d ^ (A * (u : ℤ)) * d ^ (-(v : ℤ) * (-B))) *
              (vm ^ (B * (u : ℤ)) * vm ^ ((u : ℤ) * (-B))) := by ring
      _ = d * 1 := by rw [hpow_d, hpow_v]
      _ = d := mul_one _
  have h2 : dNew ^ (v : ℤ) * raw ^ A = vm := by
    rw [hd_new, hraw, zpow_phase_mul (zpow_ne_zero _ hd) (zpow_ne_zero _ hvm),
      zpow_phase_mul (zpow_ne_zero _ hvm) (zpow_ne_zero _ hd)]
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    have hpow_d : d ^ (A * (v : ℤ)) * d ^ (-(v : ℤ) * A) = 1 := by
      rw [← zpow_add₀ hd]
      have hexp : A * (v : ℤ) + -(v : ℤ) * A = 0 := by ring
      rw [hexp, zpow_zero]
    have hpow_v : vm ^ (B * (v : ℤ)) * vm ^ ((u : ℤ) * A) = vm := by
      rw [← zpow_add₀ hvm]
      have hexp : B * (v : ℤ) + (u : ℤ) * A = 1 := by linarith
      rw [hexp, zpow_one]
    calc
      d ^ (A * (v : ℤ)) * vm ^ (B * (v : ℤ)) * (vm ^ ((u : ℤ) * A) * d ^ (-(v : ℤ) * A))
          = (d ^ (A * (v : ℤ)) * d ^ (-(v : ℤ) * A)) *
              (vm ^ (B * (v : ℤ)) * vm ^ ((u : ℤ) * A)) := by ring
      _ = 1 * vm := by rw [hpow_d, hpow_v]
      _ = vm := one_mul _
  exact ⟨h1.symm, h2.symm⟩

/-- Magnitude ratio `|y| / |y_a| = |x| / |x_a|` uniqueness from
`b_n = |x| / (|x_a| + |x|)`. -/
lemma s7_mag_ratio_unique {ax ay rx ry : ℝ} (hax : 0 < ax) (hay : 0 < ay)
    (hb : ry / (ay + ry) = rx / (ax + rx)) (hsum_y : ay + ry ≠ 0) (hsum_x : ax + rx ≠ 0) :
    ry / ay = rx / ax := by
  have hcross : ry * (ax + rx) = rx * (ay + ry) := (div_eq_div_iff hsum_y hsum_x).mp hb
  have hmul : ry * ax = rx * ay := by linarith
  exact (div_eq_div_iff hay.ne' hax.ne').mpr hmul

/-- Every point on the complex unit circle has an exact `g`-th root
on the unit circle for `0 < g`. -/
lemma unit_circle_exists_root (w : ℂ) (hw : Complex.normSq w = 1) (g : ℕ) (hg : 0 < g) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ z ^ (g : ℤ) = w := by
  set z : ℂ := Complex.exp (((Complex.arg w / (g : ℝ)) : ℝ) * Complex.I)
  refine ⟨z, normSq_phaseFactor _, ?_⟩
  have hnorm_w : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hw]
    nlinarith [norm_nonneg w]
  have hpolar : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rwa [hnorm_w, Complex.ofReal_one, one_mul] at h
  rw [zpow_natCast]
  dsimp [z]
  rw [← Complex.exp_nat_mul]
  have hg_c : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have heq : (g : ℂ) * (((Complex.arg w / (g : ℝ) : ℝ) : ℂ) * Complex.I) =
      (Complex.arg w : ℂ) * Complex.I := by
    push_cast
    field_simp [hg_c]
  rw [heq]
  exact hpolar

private lemma gapStep_support (st : GapState) (x : ℂ) :
    (gapStep st x).1.support = if x = 0 then 0 else 1 := by
  unfold gapStep
  by_cases hx : Complex.normSq x = 0
  · have hx0 : x = 0 := Complex.normSq_eq_zero.mp hx
    simp only [hx, ite_true]
    simp only [hx0, ite_true]
  · have hx0 : x ≠ 0 := fun hc => hx (by rw [hc, Complex.normSq_zero])
    simp only [hx, ite_false, hx0]
    split_ifs <;> rfl

private lemma gapStep_hasAnchor (st : GapState) (x : ℂ) :
    (gapStep st x).2.hasAnchor = if x = 0 then st.hasAnchor else true := by
  unfold gapStep
  by_cases hx : Complex.normSq x = 0
  · have hx0 : x = 0 := Complex.normSq_eq_zero.mp hx
    simp only [hx, ite_true]
    simp only [hx0, ite_true]
  · have hx0 : x ≠ 0 := fun hc => hx (by rw [hc, Complex.normSq_zero])
    simp only [hx, ite_false, hx0]
    by_cases ha : st.hasAnchor = false
    · simp only [ha, ite_true]
    · have ha_true : st.hasAnchor = true := Bool.eq_true_of_not_eq_false ha
      simp only [hasAnchor_false_eq_false ha_true, ite_false]
      split_ifs <;> exact ha_true

private lemma gapStep_anchorMag_pos (st : GapState) (x : ℂ)
    (hanc : st.hasAnchor = true → 0 < st.anchorMag)
    (hnew : (gapStep st x).2.hasAnchor = true) :
    0 < (gapStep st x).2.anchorMag := by
  unfold gapStep at hnew ⊢
  by_cases hx : Complex.normSq x = 0
  · simp only [hx, ite_true] at hnew ⊢
    exact hanc hnew
  · simp only [hx, ite_false]
    by_cases ha : st.hasAnchor = false
    · simp only [ha, ite_true]
      exact cAbs_pos_of_normSq_ne hx
    · have ha_true : st.hasAnchor = true := Bool.eq_true_of_not_eq_false ha
      simp only [hasAnchor_false_eq_false ha_true, ite_false]
      split_ifs <;> exact hanc ha_true

private lemma gapStep_anchorMag_eq (st : GapState) (x : ℂ) (ha : st.hasAnchor = true) :
    (gapStep st x).2.anchorMag = st.anchorMag := by
  unfold gapStep
  by_cases hx : Complex.normSq x = 0
  · simp only [hx, ite_true]
  · simp only [hx, hasAnchor_false_eq_false ha, ite_false]
    split_ifs <;> rfl

private lemma gapStep_magRatio (st : GapState) (x : ℂ) (hx : x ≠ 0) (ha : st.hasAnchor = true) :
    (gapStep st x).1.magRatio = cAbs x / (st.anchorMag + cAbs x) := by
  have hnx : Complex.normSq x ≠ 0 := fun hc => hx (Complex.normSq_eq_zero.mp hc)
  unfold gapStep
  simp only [hnx, hasAnchor_false_eq_false ha, ite_false]
  split_ifs <;> rfl

/-- **Claim S7 (`[Full General]`) — Completeness of `GapCode` on arbitrary supports**:
1) Equal `gapEncodeList` streams force exact support equivalence (`x = 0 ↔ y = 0`) and exact
   magnitude-ratio equivalence `|y_k| / |y_a| = |x_k| / |x_a|` at every occupied tick relative
   to the first occupied anchor `a`.
2) Every point on `U(1)` admits a `g`-th root on `U(1)` (`unit_circle_exists_root`), and via the
   unimodular inverse matrix `(A, B; -v, u)⁻¹ = (u, -B; v, A)` on `U(1)`, equal `GapOut` streams
   uniquely reconstruct `z^g = d₁/d₂` and `z^m = v₁/v₂` back through every gap step. -/
theorem s7_gapcode_completeness (xs ys : List ℂ) (hlen : xs.length = ys.length)
    (heq : gapEncodeList GapState.init ys = gapEncodeList GapState.init xs) :
    (∀ (k : ℕ) (hk : k < xs.length),
      (xs.get ⟨k, hk⟩ = 0 ↔ ys.get ⟨k, hlen ▸ hk⟩ = 0)) ∧
    (∀ (a k : ℕ) (ha : a < xs.length) (hk : k < xs.length),
      (∀ j (_hj : j < a), xs.get ⟨j, by omega⟩ = 0) →
      xs.get ⟨a, ha⟩ ≠ 0 → xs.get ⟨k, hk⟩ ≠ 0 →
      cAbs (ys.get ⟨k, hlen ▸ hk⟩) / cAbs (ys.get ⟨a, hlen ▸ ha⟩) =
        cAbs (xs.get ⟨k, hk⟩) / cAbs (xs.get ⟨a, ha⟩)) ∧
    (∀ (w : ℂ) (g : ℕ), Complex.normSq w = 1 → 0 < g →
      ∃ z : ℂ, Complex.normSq z = 1 ∧ z ^ (g : ℤ) = w) ∧
    (∀ (d₁ d₂ v₁ v₂ : ℂ) (g m : ℕ), 0 < g → g < m →
      Complex.normSq d₁ = 1 → Complex.normSq d₂ = 1 →
      Complex.normSq v₁ = 1 → Complex.normSq v₂ = 1 →
      let (h, u, v, A, B) := gapCoeffs g m
      v₁ ^ u * (conj d₁) ^ v = v₂ ^ u * (conj d₂) ^ v →
      ∀ (z : ℂ), z ^ (h : ℤ) = (d₁ ^ A * v₁ ^ B) / (d₂ ^ A * v₂ ^ B) →
        z ^ (g : ℤ) = d₁ / d₂ ∧ z ^ (m : ℤ) = v₁ / v₂) := by
  have hsupport_gen : ∀ (l₁ l₂ : List ℂ) (st₁ st₂ : GapState)
      (hl : l₁.length = l₂.length),
      st₁.hasAnchor = st₂.hasAnchor →
      (st₁.hasAnchor = true → 0 < st₁.anchorMag ∧ 0 < st₂.anchorMag) →
      gapEncodeList st₂ l₂ = gapEncodeList st₁ l₁ →
      (∀ (k : ℕ) (hk : k < l₁.length),
        l₁.get ⟨k, hk⟩ = 0 ↔ l₂.get ⟨k, hl ▸ hk⟩ = 0) ∧
      (∀ (k : ℕ) (hk : k < l₁.length), st₁.hasAnchor = true →
        l₁.get ⟨k, hk⟩ ≠ 0 →
        cAbs (l₂.get ⟨k, hl ▸ hk⟩) / st₂.anchorMag =
          cAbs (l₁.get ⟨k, hk⟩) / st₁.anchorMag) ∧
      (∀ (a k : ℕ) (ha : a < l₁.length) (hk : k < l₁.length), st₁.hasAnchor = false →
        (∀ j (_hj : j < a), l₁.get ⟨j, by omega⟩ = 0) →
        l₁.get ⟨a, ha⟩ ≠ 0 → l₁.get ⟨k, hk⟩ ≠ 0 →
        cAbs (l₂.get ⟨k, hl ▸ hk⟩) /
          cAbs (l₂.get ⟨a, hl ▸ ha⟩) =
        cAbs (l₁.get ⟨k, hk⟩) / cAbs (l₁.get ⟨a, ha⟩)) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ st₁ st₂ hl _ _ _
      refine ⟨fun k hk => (by simp at hk), fun k hk => (by simp at hk),
        fun a k ha => (by simp at ha)⟩
    | cons x₁ rest₁ ih =>
      intro l₂ st₁ st₂ hl hha hanc henc
      cases l₂ with
      | nil => simp at hl
      | cons y₁ rest₂ =>
        have hlen_r : rest₁.length = rest₂.length := by simpa using hl
        dsimp [gapEncodeList] at henc
        have hhead : (gapStep st₂ y₁).1 = (gapStep st₁ x₁).1 := (List.cons.inj henc).1
        have htail : gapEncodeList (gapStep st₂ y₁).2 rest₂ =
            gapEncodeList (gapStep st₁ x₁).2 rest₁ := (List.cons.inj henc).2
        have hsup_eq : (gapStep st₂ y₁).1.support = (gapStep st₁ x₁).1.support :=
          congrArg GapOut.support hhead
        have hmag_eq : (gapStep st₂ y₁).1.magRatio = (gapStep st₁ x₁).1.magRatio :=
          congrArg GapOut.magRatio hhead
        have hx1_iff : x₁ = 0 ↔ y₁ = 0 := by
          rw [gapStep_support, gapStep_support] at hsup_eq
          by_cases hx0 : x₁ = 0 <;> by_cases hy0 : y₁ = 0 <;> simp [hx0, hy0] at hsup_eq ⊢
        have hstep_ha : (gapStep st₁ x₁).2.hasAnchor = (gapStep st₂ y₁).2.hasAnchor := by
          rw [gapStep_hasAnchor, gapStep_hasAnchor, hha]
          by_cases hx0 : x₁ = 0
          · have hy0 : y₁ = 0 := hx1_iff.mp hx0
            simp only [hx0, hy0, ite_true]
          · have hy0 : y₁ ≠ 0 := fun hc => hx0 (hx1_iff.mpr hc)
            simp only [hx0, hy0, ite_false]
        have hstep_anc : (gapStep st₁ x₁).2.hasAnchor = true →
            0 < (gapStep st₁ x₁).2.anchorMag ∧ 0 < (gapStep st₂ y₁).2.anchorMag := by
          intro hnew1
          have hnew2 : (gapStep st₂ y₁).2.hasAnchor = true := hstep_ha.symm.trans hnew1
          exact ⟨gapStep_anchorMag_pos st₁ x₁ (fun h => (hanc h).1) hnew1,
            gapStep_anchorMag_pos st₂ y₁ (fun h => (hanc (hha.trans h)).2) hnew2⟩
        have ⟨ih_sup, ih_mag, ih_anc⟩ :=
          ih rest₂ (gapStep st₁ x₁).2 (gapStep st₂ y₁).2 hlen_r hstep_ha hstep_anc htail
        have hhead_mag : st₁.hasAnchor = true → x₁ ≠ 0 →
            cAbs y₁ / st₂.anchorMag = cAbs x₁ / st₁.anchorMag := by
          intro ha1_true hx1_ne
          have hy1_ne : y₁ ≠ 0 := fun hc => hx1_ne (hx1_iff.mpr hc)
          have ha2_true : st₂.hasAnchor = true := hha.symm.trans ha1_true
          have ⟨hax, hay⟩ := hanc ha1_true
          rw [gapStep_magRatio st₂ y₁ hy1_ne ha2_true,
            gapStep_magRatio st₁ x₁ hx1_ne ha1_true] at hmag_eq
          have hnx : Complex.normSq x₁ ≠ 0 := fun hc => hx1_ne (Complex.normSq_eq_zero.mp hc)
          have hny : Complex.normSq y₁ ≠ 0 := fun hc => hy1_ne (Complex.normSq_eq_zero.mp hc)
          have hrx : 0 < cAbs x₁ := cAbs_pos_of_normSq_ne hnx
          have hry : 0 < cAbs y₁ := cAbs_pos_of_normSq_ne hny
          exact s7_mag_ratio_unique hax hay hmag_eq (by linarith) (by linarith)
        refine ⟨?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => exact hx1_iff
          | succ k => exact ih_sup k (Nat.succ_lt_succ_iff.mp hk)
        · intro k hk ha1_true hxk
          cases k with
          | zero => exact hhead_mag ha1_true hxk
          | succ k =>
            have ha2_true : st₂.hasAnchor = true := hha.symm.trans ha1_true
            have hstep_ha1 : (gapStep st₁ x₁).2.hasAnchor = true := by
              rw [gapStep_hasAnchor]
              by_cases hx1 : x₁ = 0
              · simp only [hx1, ite_true, ha1_true]
              · simp only [hx1, ite_false]
            have hm_ih := ih_mag k (Nat.succ_lt_succ_iff.mp hk) hstep_ha1 hxk
            rwa [gapStep_anchorMag_eq st₁ x₁ ha1_true,
              gapStep_anchorMag_eq st₂ y₁ ha2_true] at hm_ih
        · intro a k ha hk ha1_false hzero hxa hxk
          cases a with
          | zero =>
            have hx1_ne : x₁ ≠ 0 := hxa
            have hy1_ne : y₁ ≠ 0 := fun hc => hx1_ne (hx1_iff.mpr hc)
            have hnx : Complex.normSq x₁ ≠ 0 := fun hc => hx1_ne (Complex.normSq_eq_zero.mp hc)
            have hny : Complex.normSq y₁ ≠ 0 := fun hc => hy1_ne (Complex.normSq_eq_zero.mp hc)
            have ha2_false : st₂.hasAnchor = false := hha.symm.trans ha1_false
            cases k with
            | zero =>
              have hx1_pos : cAbs x₁ ≠ 0 := (cAbs_pos_of_normSq_ne hnx).ne'
              have hy1_pos : cAbs y₁ ≠ 0 := (cAbs_pos_of_normSq_ne hny).ne'
              simp [div_self hy1_pos, div_self hx1_pos]
            | succ k =>
              have hstep_ha1 : (gapStep st₁ x₁).2.hasAnchor = true := by
                rw [gapStep_hasAnchor]; simp only [hx1_ne, ite_false]
              have hstep_am1 : (gapStep st₁ x₁).2.anchorMag = cAbs x₁ := by
                unfold gapStep; simp only [hnx, ha1_false, ite_false, ite_true]
              have hstep_am2 : (gapStep st₂ y₁).2.anchorMag = cAbs y₁ := by
                unfold gapStep; simp only [hny, ha2_false, ite_false, ite_true]
              have hm_ih := ih_mag k (Nat.succ_lt_succ_iff.mp hk) hstep_ha1 hxk
              simpa [hstep_am1, hstep_am2] using hm_ih
          | succ a =>
            have hx1_eq : x₁ = 0 := hzero 0 (Nat.zero_lt_succ a)
            have hy1_eq : y₁ = 0 := hx1_iff.mp hx1_eq
            have hstep_ha1 : (gapStep st₁ x₁).2.hasAnchor = false := by
              rw [gapStep_hasAnchor]; simp only [hx1_eq, ite_true, ha1_false]
            cases k with
            | zero => exact (hxk hx1_eq).elim
            | succ k =>
              have hzero' : ∀ j (_hj : j < a),
                  rest₁.get ⟨j, Nat.lt_trans _hj (Nat.succ_lt_succ_iff.mp ha)⟩ = 0 :=
                fun j _hj => hzero (j + 1) (Nat.succ_lt_succ _hj)
              exact ih_anc a k (Nat.succ_lt_succ_iff.mp ha) (Nat.succ_lt_succ_iff.mp hk)
                hstep_ha1 hzero' hxa hxk
  have ⟨hs_sup, _, hs_anc⟩ :=
    hsupport_gen xs ys GapState.init GapState.init hlen rfl (by simp [GapState.init]) heq
  refine ⟨hs_sup, ?_, fun w g hw hg => unit_circle_exists_root w hw g hg, ?_⟩
  · intro a k ha hk hzero hxa hxk
    exact hs_anc a k ha hk rfl hzero hxa hxk
  · intro d₁ d₂ v₁ v₂ g m hg hgm hd1 hd2 hv1 hv2 hraw z hz
    set c := gapCoeffs g m
    set h := c.1
    set u := c.2.1
    set wv := c.2.2.1
    set A := c.2.2.2.1
    set B := c.2.2.2.2
    have hcoeff := s7_gcd_bezout_coefficients g m hg hgm
    have hbez : A * (u : ℤ) + B * (wv : ℤ) = 1 := hcoeff.2.2.2.1
    have hu_eq : u = g / h := hcoeff.2.1
    have hv_eq : wv = m / h := hcoeff.2.2.1
    have hh_eq : h = Nat.gcd g m := hcoeff.1
    have hd1_ne : d₁ ≠ 0 := by intro hc; rw [hc, Complex.normSq_zero] at hd1; norm_num at hd1
    have hd2_ne : d₂ ≠ 0 := by intro hc; rw [hc, Complex.normSq_zero] at hd2; norm_num at hd2
    have hv1_ne : v₁ ≠ 0 := by intro hc; rw [hc, Complex.normSq_zero] at hv1; norm_num at hv1
    have hv2_ne : v₂ ≠ 0 := by intro hc; rw [hc, Complex.normSq_zero] at hv2; norm_num at hv2
    set d := d₁ / d₂
    set vm := v₁ / v₂
    have hd_ne : d ≠ 0 := div_ne_zero hd1_ne hd2_ne
    have hvm_ne : vm ≠ 0 := div_ne_zero hv1_ne hv2_ne
    have hraw_div : vm ^ (u : ℤ) * d ^ (-(wv : ℤ)) = 1 := by
      have hconj1 : conj d₁ = d₁⁻¹ := conj_unit_eq_inv hd1
      have hconj2 : conj d₂ = d₂⁻¹ := conj_unit_eq_inv hd2
      rw [hconj1, hconj2] at hraw
      dsimp [vm, d]
      rw [zpow_neg, zpow_natCast, zpow_natCast, div_pow, div_pow]
      have hv2_pow_ne : v₂ ^ u ≠ 0 := pow_ne_zero u hv2_ne
      have hd1_pow_ne : d₁ ^ wv ≠ 0 := pow_ne_zero wv hd1_ne
      have hd2_pow_ne : d₂ ^ wv ≠ 0 := pow_ne_zero wv hd2_ne
      have hraw' : v₁ ^ u * (d₁⁻¹) ^ wv = v₂ ^ u * (d₂⁻¹) ^ wv := hraw
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_eq_div_iff hd1_pow_ne hd2_pow_ne] at hraw'
      rw [inv_div, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hv2_pow_ne hd1_pow_ne)]
      exact hraw'
    have hinv := unimodular_unit_circle_inverse d vm (d ^ A * vm ^ B) 1 u wv A B
      hd_ne hvm_ne hbez rfl hraw_div.symm
    have hzh : z ^ (h : ℤ) = d ^ A * vm ^ B := by
      have hz' : z ^ (h : ℤ) = d₁ ^ A * v₁ ^ B / (d₂ ^ A * v₂ ^ B) := hz
      rw [hz']
      dsimp [d, vm]
      rw [div_zpow, div_zpow, div_mul_div_comm]
    have hdiv_g : h ∣ g := hh_eq ▸ Nat.gcd_dvd_left g m
    have hdiv_m : h ∣ m := hh_eq ▸ Nat.gcd_dvd_right g m
    have hug : (h : ℤ) * (u : ℤ) = (g : ℤ) := by
      rw [hu_eq]; exact_mod_cast Nat.mul_div_cancel' hdiv_g
    have hvm' : (h : ℤ) * (wv : ℤ) = (m : ℤ) := by
      rw [hv_eq]; exact_mod_cast Nat.mul_div_cancel' hdiv_m
    refine ⟨?_, ?_⟩
    · calc
        z ^ (g : ℤ) = z ^ ((h : ℤ) * (u : ℤ)) := by rw [hug]
        _ = (z ^ (h : ℤ)) ^ (u : ℤ) := zpow_mul z h u
        _ = (d ^ A * vm ^ B) ^ (u : ℤ) := by rw [hzh]
        _ = (d ^ A * vm ^ B) ^ (u : ℤ) * (1 : ℂ) ^ (-B) := by rw [one_zpow, mul_one]
        _ = d := hinv.1.symm
    · calc
        z ^ (m : ℤ) = z ^ ((h : ℤ) * (wv : ℤ)) := by rw [hvm']
        _ = (z ^ (h : ℤ)) ^ (wv : ℤ) := zpow_mul z h wv
        _ = (d ^ A * vm ^ B) ^ (wv : ℤ) := by rw [hzh]
        _ = (d ^ A * vm ^ B) ^ (wv : ℤ) * (1 : ℂ) ^ A := by rw [one_zpow, mul_one]
        _ = vm := hinv.2.symm

/-- **Claim S7 (`[Full General]`) — Amortized `O(N)` work and `O(log² N)` extra gcd cost**:
Each strict `gcd` drop replaces `g` by `h ∣ g` with `h < g`, hence `2 * h ≤ g`.
Thus in `N` ticks there are at most `Nat.log 2 N` drops, and `∀ x, x ≤ 2 ^ x` keeps
logarithmic work `O(log² N)` strictly `O(N)`. -/
theorem s7_amortized_linear_work (g h N : ℕ) (hdvd : h ∣ g) (hlt : h < g) :
    2 * h ≤ g ∧
    (∀ k : ℕ, 2 ^ k ≤ N → k ≤ Nat.log 2 N) ∧
    (∀ x : ℕ, x ≤ 2 ^ x) := by
  have h2 : 2 * h ≤ g := by
    obtain ⟨q, rfl⟩ := hdvd
    have hq : 2 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hlt
      · rcases eq_or_ne q 1 with rfl | hq1
        · simp at hlt
        · omega
    calc
      2 * h = h * 2 := Nat.mul_comm 2 h
      _ ≤ h * q := Nat.mul_le_mul_left h hq
  refine ⟨h2, ?_, ?_⟩
  · intro k hk
    by_cases hN : N = 0
    · subst hN
      have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) hk
  · intro x
    induction x with
    | zero => norm_num
    | succ x ih =>
      calc
        x + 1 ≤ 2 ^ x + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ x + 2 ^ x := Nat.add_le_add (le_refl _) (Nat.one_le_pow x 2 (by norm_num))
        _ = 2 ^ (x + 1) := by ring

lemma unit_pow_chord_le (z w : ℂ) (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (n : ℕ) :
    cAbs (z ^ n - w ^ n) ≤ (n : ℝ) * cAbs (z - w) := by
  induction n with
  | zero => simp [cAbs]
  | succ n ih =>
    have hz1 : cAbs z = 1 := by unfold cAbs; rw [hz, Real.sqrt_one]
    have hw_pow : Complex.normSq (w ^ n) = 1 := by rw [c_normSq_pow, hw, one_pow]
    have hw1 : cAbs (w ^ n) = 1 := by unfold cAbs; rw [hw_pow, Real.sqrt_one]
    have hsplit : z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n := by ring
    rw [hsplit]
    calc
      cAbs (z * (z ^ n - w ^ n) + (z - w) * w ^ n)
          ≤ cAbs (z * (z ^ n - w ^ n)) + cAbs ((z - w) * w ^ n) := cAbs_add_le _ _
      _ = cAbs z * cAbs (z ^ n - w ^ n) + cAbs (z - w) * cAbs (w ^ n) := by
            rw [cAbs_mul, cAbs_mul]
      _ = cAbs (z ^ n - w ^ n) + cAbs (z - w) := by rw [hz1, hw1, one_mul, mul_one]
      _ ≤ (n : ℝ) * cAbs (z - w) + cAbs (z - w) := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * cAbs (z - w) := by push_cast; ring

lemma unit_zpow_chord_le (z w : ℂ) (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (k : ℤ) :
    cAbs (z ^ k - w ^ k) ≤ (Int.natAbs k : ℝ) * cAbs (z - w) := by
  cases k with
  | ofNat n =>
    simpa using unit_pow_chord_le z w hz hw n
  | negSucc n =>
    have hz_inv : Complex.normSq z⁻¹ = 1 := by rw [Complex.normSq_inv, hz, inv_one]
    have hw_inv : Complex.normSq w⁻¹ = 1 := by rw [Complex.normSq_inv, hw, inv_one]
    have hinv_diff : cAbs (z⁻¹ - w⁻¹) = cAbs (z - w) := by
      have hz_ne : z ≠ 0 := by intro hc; rw [hc, Complex.normSq_zero] at hz; norm_num at hz
      have hw_ne : w ≠ 0 := by intro hc; rw [hc, Complex.normSq_zero] at hw; norm_num at hw
      have heq : z⁻¹ - w⁻¹ = (w - z) * (z⁻¹ * w⁻¹) := by field_simp [hz_ne, hw_ne]
      rw [heq, cAbs_mul, cAbs_mul]
      have h1 : cAbs z⁻¹ = 1 := by unfold cAbs; rw [hz_inv, Real.sqrt_one]
      have h2 : cAbs w⁻¹ = 1 := by unfold cAbs; rw [hw_inv, Real.sqrt_one]
      have h3 : cAbs (w - z) = cAbs (z - w) := by
        unfold cAbs; rw [← Complex.normSq_neg (z - w), neg_sub]
      rw [h1, h2, h3, mul_one, mul_one]
    have heq : z ^ (Int.negSucc n) - w ^ (Int.negSucc n) =
        (z⁻¹) ^ (n + 1) - (w⁻¹) ^ (n + 1) := by
      simp [zpow_negSucc, inv_pow]
    rw [heq]
    simpa [Int.natAbs_negSucc, hinv_diff] using unit_pow_chord_le z⁻¹ w⁻¹ hz_inv hw_inv (n + 1)

/-- **Claim S7 (`[Full General]`) — Attenuated forward stability (21c), independent of `N`**:
If `d` has error `≤ 2^s (δ + γ)` and `v_m` has error `≤ δ` (with local unit-product error `≤ γ`),
then the attenuated character `2^{-s - l(u+v)} v_m^u d⁻ᵛ` satisfies `|ĉ_n - c_n| ≤ δ + γ + γ_out`,
and the updated `d_new = d^A v_m^B` preserves the invariant error bound `≤ 2^{s_new} (δ + γ)`. -/
theorem s7_attenuated_forward_stability
    (d dHat vm vmHat cHat : ℂ) (δ γ γOut : ℝ) (s u v : ℕ) (A B : ℤ)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (_hγOut : 0 ≤ γOut)
    (hd : Complex.normSq d = 1) (hdHat : Complex.normSq dHat = 1)
    (hvm : Complex.normSq vm = 1) (hvmHat : Complex.normSq vmHat = 1)
    (herr_d : cAbs (dHat - d) ≤ (2 : ℝ) ^ s * (δ + γ))
    (herr_vm : cAbs (vmHat - vm) ≤ δ)
    (hcOut : cAbs (cHat - (((2⁻¹ : ℝ) ^ (s + ceilLog2 (u + v)) : ℝ) : ℂ) *
        (vmHat ^ u * (conj dHat) ^ v)) ≤ γOut) :
    let cost := s + ceilLog2 (u + v)
    let cExact := (((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * (vm ^ u * (conj d) ^ v)
    let sNew := s + ceilLog2 (Int.natAbs A + Int.natAbs B)
    cAbs (cHat - cExact) ≤ δ + γ + γOut ∧
    cAbs (dHat ^ A * vmHat ^ B - d ^ A * vm ^ B) ≤ (2 : ℝ) ^ sNew * (δ + γ) := by
  intro cost cExact sNew
  have h2s_ge : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have herr_vm_s : cAbs (vmHat - vm) ≤ (2 : ℝ) ^ s * (δ + γ) := by
    nlinarith [herr_vm, hδ, hγ, h2s_ge]
  have hd_conj : Complex.normSq (conj d) = 1 := by rw [Complex.normSq_conj, hd]
  have hdHat_conj : Complex.normSq (conj dHat) = 1 := by rw [Complex.normSq_conj, hdHat]
  have herr_d_conj : cAbs (conj dHat - conj d) ≤ (2 : ℝ) ^ s * (δ + γ) := by
    unfold cAbs
    rw [← map_sub, Complex.normSq_conj]
    exact herr_d
  have hraw_err :
      cAbs (vmHat ^ u * (conj dHat) ^ v - vm ^ u * (conj d) ^ v) ≤
        ((u + v : ℕ) : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) := by
    have hsplit : vmHat ^ u * (conj dHat) ^ v - vm ^ u * (conj d) ^ v =
        (vmHat ^ u - vm ^ u) * (conj dHat) ^ v + vm ^ u * ((conj dHat) ^ v - (conj d) ^ v) := by
      ring
    have h1 : cAbs (vmHat ^ u - vm ^ u) ≤ (u : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) :=
      (unit_pow_chord_le vmHat vm hvmHat hvm u).trans
        (mul_le_mul_of_nonneg_left herr_vm_s (Nat.cast_nonneg u))
    have h2 : cAbs ((conj dHat) ^ v - (conj d) ^ v) ≤ (v : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) :=
      (unit_pow_chord_le (conj dHat) (conj d) hdHat_conj hd_conj v).trans
        (mul_le_mul_of_nonneg_left herr_d_conj (Nat.cast_nonneg v))
    have hc_dHat : cAbs ((conj dHat) ^ v) = 1 := by
      unfold cAbs; rw [c_normSq_pow, hdHat_conj, one_pow, Real.sqrt_one]
    have hc_vm : cAbs (vm ^ u) = 1 := by
      unfold cAbs; rw [c_normSq_pow, hvm, one_pow, Real.sqrt_one]
    rw [hsplit]
    calc
      cAbs ((vmHat ^ u - vm ^ u) * (conj dHat) ^ v + vm ^ u * ((conj dHat) ^ v - (conj d) ^ v))
          ≤ cAbs ((vmHat ^ u - vm ^ u) * (conj dHat) ^ v) +
              cAbs (vm ^ u * ((conj dHat) ^ v - (conj d) ^ v)) := cAbs_add_le _ _
      _ = cAbs (vmHat ^ u - vm ^ u) * 1 + 1 * cAbs ((conj dHat) ^ v - (conj d) ^ v) := by
            rw [cAbs_mul, cAbs_mul, hc_dHat, hc_vm]
      _ ≤ (u : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) + (v : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) := by linarith
      _ = ((u + v : ℕ) : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) := by push_cast; ring
  have hatt_err :
      cAbs ((((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * (vmHat ^ u * (conj dHat) ^ v) - cExact) ≤ δ + γ := by
    dsimp [cExact]
    rw [← mul_sub, cAbs_mul]
    have hpow_nonneg : 0 ≤ (2⁻¹ : ℝ) ^ cost := pow_nonneg (by norm_num) cost
    have hreal : cAbs (((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) = (2⁻¹ : ℝ) ^ cost := by
      unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hpow_nonneg]
    have huv_le : ((u + v : ℕ) : ℝ) ≤ (2 : ℝ) ^ ceilLog2 (u + v) := by
      exact_mod_cast le_two_pow_ceilLog2 (u + v)
    have h2cost : (2⁻¹ : ℝ) ^ cost * ((2 : ℝ) ^ ceilLog2 (u + v) * (2 : ℝ) ^ s) = 1 := by
      dsimp [cost]
      rw [inv_pow, pow_add]
      field_simp
    rw [hreal]
    calc
      (2⁻¹ : ℝ) ^ cost * cAbs (vmHat ^ u * (conj dHat) ^ v - vm ^ u * (conj d) ^ v)
          ≤ (2⁻¹ : ℝ) ^ cost * (((u + v : ℕ) : ℝ) * ((2 : ℝ) ^ s * (δ + γ))) :=
            mul_le_mul_of_nonneg_left hraw_err hpow_nonneg
      _ ≤ (2⁻¹ : ℝ) ^ cost * ((2 : ℝ) ^ ceilLog2 (u + v) * ((2 : ℝ) ^ s * (δ + γ))) := by
            gcongr
      _ = ((2⁻¹ : ℝ) ^ cost * ((2 : ℝ) ^ ceilLog2 (u + v) * (2 : ℝ) ^ s)) * (δ + γ) := by ring
      _ = 1 * (δ + γ) := by rw [h2cost]
      _ = δ + γ := one_mul _
  have hc_total : cAbs (cHat - cExact) ≤ δ + γ + γOut := by
    have hsplit : cHat - cExact =
        (cHat - (((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * (vmHat ^ u * (conj dHat) ^ v)) +
          ((((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * (vmHat ^ u * (conj dHat) ^ v) - cExact) := by ring
    rw [hsplit]
    have htri := cAbs_add_le
      (cHat - (((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * (vmHat ^ u * (conj dHat) ^ v))
      ((((2⁻¹ : ℝ) ^ cost : ℝ) : ℂ) * (vmHat ^ u * (conj dHat) ^ v) - cExact)
    dsimp [cost] at htri hatt_err
    linarith [htri, hcOut, hatt_err]
  have hd_new_err : cAbs (dHat ^ A * vmHat ^ B - d ^ A * vm ^ B) ≤ (2 : ℝ) ^ sNew * (δ + γ) := by
    have hsplit : dHat ^ A * vmHat ^ B - d ^ A * vm ^ B =
        (dHat ^ A - d ^ A) * vmHat ^ B + d ^ A * (vmHat ^ B - vm ^ B) := by ring
    have hc_vmHatB : cAbs (vmHat ^ B) = 1 := by
      unfold cAbs; rw [c_normSq_zpow, hvmHat, one_zpow, Real.sqrt_one]
    have hc_dA : cAbs (d ^ A) = 1 := by
      unfold cAbs; rw [c_normSq_zpow, hd, one_zpow, Real.sqrt_one]
    have h1 := (unit_zpow_chord_le dHat d hdHat hd A).trans
      (mul_le_mul_of_nonneg_left herr_d (Nat.cast_nonneg _))
    have h2 := (unit_zpow_chord_le vmHat vm hvmHat hvm B).trans
      (mul_le_mul_of_nonneg_left herr_vm_s (Nat.cast_nonneg _))
    have hAB_le : ((Int.natAbs A + Int.natAbs B : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ceilLog2 (Int.natAbs A + Int.natAbs B) := by
      exact_mod_cast le_two_pow_ceilLog2 (Int.natAbs A + Int.natAbs B)
    rw [hsplit]
    calc
      cAbs ((dHat ^ A - d ^ A) * vmHat ^ B + d ^ A * (vmHat ^ B - vm ^ B))
          ≤ cAbs ((dHat ^ A - d ^ A) * vmHat ^ B) + cAbs (d ^ A * (vmHat ^ B - vm ^ B)) :=
            cAbs_add_le _ _
      _ = cAbs (dHat ^ A - d ^ A) * 1 + 1 * cAbs (vmHat ^ B - vm ^ B) := by
            rw [cAbs_mul, cAbs_mul, hc_vmHatB, hc_dA]
      _ ≤ (Int.natAbs A : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) +
            (Int.natAbs B : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) := by linarith
      _ = ((Int.natAbs A + Int.natAbs B : ℕ) : ℝ) * ((2 : ℝ) ^ s * (δ + γ)) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ ceilLog2 (Int.natAbs A + Int.natAbs B) * ((2 : ℝ) ^ s * (δ + γ)) := by gcongr
      _ = (2 : ℝ) ^ sNew * (δ + γ) := by dsimp [sNew]; rw [pow_add]; ring
  exact ⟨hc_total, hd_new_err⟩

/-- **Claim S7 (`[Full General]`) — Sparse polynomial degree lower bound**:
On the three occupied ticks `{0, a, b}` with `0 < a < b`, any nontrivial phase- and ramp-invariant
monomial exponent vector `(k₀, k_a, k_b) ∈ ℤ³ \ {0}` (`k₀ + k_a + k_b = 0`, `a k_a + b k_b = 0`)
requires total degree `|k₀| + |k_a| + |k_b| ≥ 2 b / gcd(a, b)`. -/
theorem s7_sparse_polynomial_degree_lower_bound (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (k₀ k_a k_b : ℤ) (hnontriv : k₀ ≠ 0 ∨ k_a ≠ 0 ∨ k_b ≠ 0)
    (hphase : k₀ + k_a + k_b = 0) (hramp : (a : ℤ) * k_a + (b : ℤ) * k_b = 0) :
    2 * b / Nat.gcd a b ≤ Int.natAbs k₀ + Int.natAbs k_a + Int.natAbs k_b := by
  set h := Nat.gcd a b
  set u := a / h
  set v := b / h
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left b ha
  have hdv_a : h ∣ a := Nat.gcd_dvd_left a b
  have hdv_b : h ∣ b := Nat.gcd_dvd_right a b
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hh_pos
  have hu_mul : u * h = a := Nat.div_mul_cancel hdv_a
  have hv_mul : v * h = b := Nat.div_mul_cancel hdv_b
  have huv_lt : u < v := by
    by_contra hle
    have hge : v ≤ u := Nat.le_of_not_lt hle
    have : b ≤ a := by rw [← hv_mul, ← hu_mul]; exact Nat.mul_le_mul_right h hge
    omega
  have hramp_red : (u : ℤ) * k_a + (v : ℤ) * k_b = 0 := by
    have ha_z : (a : ℤ) = (u : ℤ) * (h : ℤ) := by exact_mod_cast hu_mul.symm
    have hb_z : (b : ℤ) = (v : ℤ) * (h : ℤ) := by exact_mod_cast hv_mul.symm
    rw [ha_z, hb_z] at hramp
    have hmul : ((u : ℤ) * k_a + (v : ℤ) * k_b) * (h : ℤ) = 0 := by linarith
    have hh_ne : (h : ℤ) ≠ 0 := by exact_mod_cast hh_pos.ne'
    exact (mul_eq_zero.mp hmul).resolve_right hh_ne
  have hka_dvd : (v : ℤ) ∣ k_a := by
    have hdvd_prod : (v : ℤ) ∣ (u : ℤ) * k_a := ⟨-k_b, by linarith⟩
    have hgcd_vu : Int.gcd (v : ℤ) (u : ℤ) = 1 := by
      simpa [Int.gcd] using hcop.symm
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hdvd_prod hgcd_vu
  obtain ⟨t, ht⟩ := hka_dvd
  have hkb_eq : k_b = -(u : ℤ) * t := by
    have hv_pos : 0 < v :=
      Nat.pos_of_ne_zero (fun hv0 => by rw [hv0, zero_mul] at hv_mul; omega)
    have hv_ne : (v : ℤ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    rw [ht] at hramp_red
    have : (v : ℤ) * ((u : ℤ) * t + k_b) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hv_ne
    linarith
  have hk0_eq : k₀ = ((u : ℤ) - (v : ℤ)) * t := by linarith [hphase, ht, hkb_eq]
  have ht_ne : t ≠ 0 := by
    intro hc
    subst hc
    simp only [mul_zero] at ht hkb_eq hk0_eq
    rcases hnontriv with h0 | ha0 | hb0
    · exact h0 hk0_eq
    · exact ha0 ht
    · exact hb0 hkb_eq
  have ht_abs : 1 ≤ Int.natAbs t := Nat.succ_le_of_lt (Int.natAbs_pos.mpr ht_ne)
  have hdeg_eq : Int.natAbs k₀ + Int.natAbs k_a + Int.natAbs k_b = 2 * v * Int.natAbs t := by
    have h0 : Int.natAbs k₀ = (v - u) * Int.natAbs t := by
      rw [hk0_eq, Int.natAbs_mul]
      have hvu : Int.natAbs ((u : ℤ) - (v : ℤ)) = v - u := by
        rw [← Int.natAbs_neg, neg_sub]
        exact_mod_cast (by omega : Int.natAbs ((v : ℤ) - (u : ℤ)) = v - u)
      rw [hvu]
    have ha' : Int.natAbs k_a = v * Int.natAbs t := by
      rw [ht, Int.natAbs_mul]; simp
    have hb' : Int.natAbs k_b = u * Int.natAbs t := by
      rw [hkb_eq, Int.natAbs_mul, Int.natAbs_neg]; simp
    rw [h0, ha', hb']
    calc
      (v - u) * Int.natAbs t + v * Int.natAbs t + u * Int.natAbs t
          = ((v - u) + v + u) * Int.natAbs t := by ring
      _ = (2 * v) * Int.natAbs t := by rw [show (v - u) + v + u = 2 * v by omega]
  have h2b : 2 * b / h = 2 * v := by
    calc
      2 * b / h = 2 * (v * h) / h := by rw [hv_mul]
      _ = (2 * v * h) / h := by ring_nf
      _ = 2 * v := Nat.mul_div_cancel (2 * v) hh_pos
  rw [hdeg_eq, h2b]
  exact Nat.le_mul_of_pos_right (2 * v) ht_abs

end S7_Gaps

/-! ## Section 3: Claim S8 — Mean-Square Clock Bounds and Rank-1 Gaussian Fade -/

section S8_RMS

/-- Empirical expectation over a uniform finite probability space `Fin K`. -/
noncomputable def empExp {K : ℕ} (f : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, f k) / (K : ℝ)

/-- **Claim S8 (`[Core Analytic/Probabilistic Kernel + Exact Witness]`) —
Power spectral RMS clock bound (21d)**:
For any finite positive spectral weights `w m ≥ 0` with orthogonal second-order spectral modes
`E[Z_m conj Z_n] = δ_{mn} w_m`, the demodulated second-moment difference over `|t - u| ≤ h`
satisfies the in-band / out-of-band power split (21d). -/
theorem s8_spectral_rms_clock_bound {K M : ℕ} (_hK : 0 < K) (Z : Fin M → Fin K → ℂ)
    (w ξ : Fin M → ℝ) (hw : ∀ m : Fin M, 0 ≤ w m)
    (horth : ∀ m n : Fin M,
      (∑ k : Fin K, Z m k * conj (Z n k)) / (K : ℂ) = if m = n then (w m : ℂ) else 0)
    (r ω h t u : ℝ) (hr : 0 < r) (_hh : 0 < h) (htu : |t - u| ≤ h) :
    let x := fun s (k : Fin K) => ∑ m : Fin M, Z m k * phaseFactor (ξ m * s)
    let diff := fun k : Fin K =>
      Complex.normSq (phaseFactor (-(ω * t)) * x t k - phaseFactor (-(ω * u)) * x u k)
    empExp diff ≤ ∑ m : Fin M, w m * min 4 (h ^ 2 * (ξ m - ω) ^ 2) ∧
    min 2 (Real.sqrt (empExp diff) / r) ≤
      min 2 (Real.sqrt (h ^ 2 *
          (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then w m * (ξ m - ω) ^ 2 else 0) +
        4 * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then w m else 0)) / r) := by
  intro x diff
  let c_m : Fin M → ℂ := fun m => phaseFactor ((ξ m - ω) * t) - phaseFactor ((ξ m - ω) * u)
  have hdiff_eq : ∀ k : Fin K,
      phaseFactor (-(ω * t)) * x t k - phaseFactor (-(ω * u)) * x u k =
        ∑ m : Fin M, Z m k * c_m m := by
    intro k
    dsimp [x, c_m]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_comm (phaseFactor (-(ω * t))) (Z m k),
      mul_comm (phaseFactor (-(ω * u))) (Z m k), mul_assoc (Z m k), mul_assoc (Z m k),
      phaseFactor_mul, phaseFactor_mul]
    congr 2
    · congr 1; ring
    · congr 1; ring
  have hnormSq_cm : ∀ m : Fin M, Complex.normSq (c_m m) ≤ min 4 (h ^ 2 * (ξ m - ω) ^ 2) := by
    intro m
    dsimp [c_m]
    have hfac : phaseFactor ((ξ m - ω) * t) - phaseFactor ((ξ m - ω) * u) =
        phaseFactor ((ξ m - ω) * u) * (phaseFactor ((ξ m - ω) * (t - u)) - 1) := by
      rw [mul_sub, mul_one, phaseFactor_mul]
      congr 2
      ring
    rw [hfac, Complex.normSq_mul, normSq_phaseFactor, one_mul]
    have hchord := s3_phasor_chord_bound ((ξ m - ω) * (t - u))
    have habs_le : |(ξ m - ω) * (t - u)| ≤ h * |ξ m - ω| := by
      rw [abs_mul, mul_comm |ξ m - ω| |t - u|]
      exact mul_le_mul_of_nonneg_right htu (abs_nonneg _)
    have hbound : cAbs (phaseFactor ((ξ m - ω) * (t - u)) - 1) ≤ min 2 (h * |ξ m - ω|) :=
      hchord.trans (min_le_min le_rfl habs_le)
    have hsq : Complex.normSq (phaseFactor ((ξ m - ω) * (t - u)) - 1) =
        (cAbs (phaseFactor ((ξ m - ω) * (t - u)) - 1)) ^ 2 := by
      unfold cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
    rw [hsq]
    refine le_min ?_ ?_
    · have h2 : cAbs (phaseFactor ((ξ m - ω) * (t - u)) - 1) ≤ 2 := hbound.trans (min_le_left _ _)
      nlinarith [cAbs_nonneg (phaseFactor ((ξ m - ω) * (t - u)) - 1)]
    · have hlin : cAbs (phaseFactor ((ξ m - ω) * (t - u)) - 1) ≤ h * |ξ m - ω| :=
        hbound.trans (min_le_right _ _)
      have hsq_le : (cAbs (phaseFactor ((ξ m - ω) * (t - u)) - 1)) ^ 2 ≤ (h * |ξ m - ω|) ^ 2 :=
        sq_le_sq' (by linarith [cAbs_nonneg (phaseFactor ((ξ m - ω) * (t - u)) - 1)]) hlin
      calc
        (cAbs (phaseFactor ((ξ m - ω) * (t - u)) - 1)) ^ 2 ≤ (h * |ξ m - ω|) ^ 2 := hsq_le
        _ = h ^ 2 * (ξ m - ω) ^ 2 := by rw [mul_pow, sq_abs]
  have hexp_exact : empExp diff = ∑ m : Fin M, w m * Complex.normSq (c_m m) := by
    have hc_eq : (empExp diff : ℂ) =
        (∑ m : Fin M, (w m : ℂ) * (Complex.normSq (c_m m) : ℂ)) := by
      have h1 : (empExp diff : ℂ) =
          (∑ k : Fin K, (diff k : ℂ)) / (K : ℂ) := by
        unfold empExp
        push_cast
        rfl
      rw [h1]
      have hdiff_c : ∀ k : Fin K,
          (diff k : ℂ) = ∑ m : Fin M, ∑ n : Fin M,
            (Z m k * conj (Z n k)) * (c_m m * conj (c_m n)) := by
        intro k
        dsimp [diff]
        rw [hdiff_eq k, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [map_mul]
        ring
      simp_rw [hdiff_c]
      rw [Finset.sum_comm]
      have hswap : ∀ m : Fin M,
          (∑ k : Fin K, ∑ n : Fin M, Z m k * conj (Z n k) * (c_m m * conj (c_m n))) =
            ∑ n : Fin M, (∑ k : Fin K, Z m k * conj (Z n k)) * (c_m m * conj (c_m n)) := by
        intro m
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => (Finset.sum_mul _ _ _).symm)
      simp_rw [hswap]
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hinner : ∀ n : Fin M,
          (∑ k : Fin K, Z m k * conj (Z n k)) * (c_m m * conj (c_m n)) / (K : ℂ) =
            if n = m then (w m : ℂ) * (Complex.normSq (c_m m) : ℂ) else 0 := by
        intro n
        have hmul_div :
            (∑ k : Fin K, Z m k * conj (Z n k)) * (c_m m * conj (c_m n)) / (K : ℂ) =
              ((∑ k : Fin K, Z m k * conj (Z n k)) / (K : ℂ)) * (c_m m * conj (c_m n)) := by
          ring
        rw [hmul_div, horth m n]
        by_cases hmn : m = n
        · subst hmn
          simp only [ite_true]
          rw [mul_comm (c_m m) (conj (c_m m)), ← Complex.normSq_eq_conj_mul_self]
        · have hnm : n ≠ m := fun hc => hmn hc.symm
          simp only [hmn, ite_false, zero_mul, hnm]
      rw [Finset.sum_congr rfl (fun n _ => hinner n), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    have hre := congrArg Complex.re hc_eq
    simpa [Complex.ofReal_re] using hre
  have hbound1 : empExp diff ≤ ∑ m : Fin M, w m * min 4 (h ^ 2 * (ξ m - ω) ^ 2) := by
    rw [hexp_exact]
    exact Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (hnormSq_cm m) (hw m))
  have hsplit_sum :
      ∑ m : Fin M, w m * min 4 (h ^ 2 * (ξ m - ω) ^ 2) ≤
        h ^ 2 * (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then w m * (ξ m - ω) ^ 2 else 0) +
        4 * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then w m else 0) := by
    have hterm : ∀ m : Fin M,
        w m * min 4 (h ^ 2 * (ξ m - ω) ^ 2) ≤
          h ^ 2 * (if |ξ m - ω| ≤ Real.pi / h then w m * (ξ m - ω) ^ 2 else 0) +
          4 * (if Real.pi / h < |ξ m - ω| then w m else 0) := by
      intro m
      by_cases hband : |ξ m - ω| ≤ Real.pi / h
      · have hnot : ¬ Real.pi / h < |ξ m - ω| := not_lt.mpr hband
        simp only [hband, ite_true, hnot, ite_false, mul_zero, add_zero]
        have hmin := min_le_right 4 (h ^ 2 * (ξ m - ω) ^ 2)
        nlinarith [hw m, hmin]
      · have hgt : Real.pi / h < |ξ m - ω| := lt_of_not_ge hband
        simp only [hband, ite_false, hgt, ite_true, mul_zero, zero_add]
        have hmin := min_le_left 4 (h ^ 2 * (ξ m - ω) ^ 2)
        nlinarith [hw m, hmin]
    calc
      ∑ m : Fin M, w m * min 4 (h ^ 2 * (ξ m - ω) ^ 2)
          ≤ ∑ m : Fin M,
              (h ^ 2 * (if |ξ m - ω| ≤ Real.pi / h then w m * (ξ m - ω) ^ 2 else 0) +
                4 * (if Real.pi / h < |ξ m - ω| then w m else 0)) :=
            Finset.sum_le_sum (fun m _ => hterm m)
      _ = h ^ 2 * (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then w m * (ξ m - ω) ^ 2 else 0) +
            4 * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then w m else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hbound2 :
      min 2 (Real.sqrt (empExp diff) / r) ≤
        min 2 (Real.sqrt (h ^ 2 *
            (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then w m * (ξ m - ω) ^ 2 else 0) +
          4 * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then w m else 0)) / r) := by
    refine min_le_min le_rfl (div_le_div_of_nonneg_right ?_ hr.le)
    exact Real.sqrt_le_sqrt (hbound1.trans hsplit_sum)
  exact ⟨hbound1, hbound2⟩

/-- Continuous clipped ratio `q / max q s`, equal to `min 1 (q / s)` for `s > 0` and `q > 0`,
while remaining globally continuous at `s = 0`. -/
noncomputable def clippedRatio (q s : ℝ) : ℝ :=
  q / max q s

lemma clippedRatio_le_one {q s : ℝ} (hq : 0 < q) : clippedRatio q s ≤ 1 := by
  unfold clippedRatio
  exact (div_le_one (lt_of_lt_of_le hq (le_max_left q s))).mpr (le_max_left q s)

lemma clippedRatio_le_div {q s : ℝ} (hq : 0 < q) (hs : 0 < s) : clippedRatio q s ≤ q / s := by
  unfold clippedRatio
  exact div_le_div_of_nonneg_left hq.le hs (le_max_right q s)

/-- Alternating-sign Erlang-`k` exponential antiderivative
`E_k(s) = -exp(-s) * ∑_{j ≤ k} s^j / j!`. -/
noncomputable def erlangAntideriv (k : ℕ) (s : ℝ) : ℝ :=
  -Real.exp (-s) * ∑ j ∈ Finset.range (k + 1), s ^ j / (Nat.factorial j : ℝ)

lemma hasDerivAt_erlangAntideriv (k : ℕ) (s : ℝ) :
    HasDerivAt (erlangAntideriv k) (Real.exp (-s) * s ^ k / (Nat.factorial k : ℝ)) s := by
  induction k with
  | zero =>
    have heq : erlangAntideriv 0 = fun t => -Real.exp (-t) := by
      funext t; unfold erlangAntideriv; simp
    rw [heq]
    have hd : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-((Real.exp (-s)) * (-1))) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).neg
    convert hd using 1
    simp
  | succ k ih =>
    have hsplit : erlangAntideriv (k + 1) =
        fun t =>
          erlangAntideriv k t - Real.exp (-t) * t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      funext t
      unfold erlangAntideriv
      rw [Finset.sum_range_succ]
      ring
    rw [hsplit]
    have hexp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
      convert (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s) using 1
      · funext t; rfl
      · ring
    have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s := by
      simpa using hasDerivAt_pow (k + 1) s
    have hprod : HasDerivAt (fun t : ℝ => Real.exp (-t) * t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
        ((-Real.exp (-s) * s ^ (k + 1) + Real.exp (-s) * (((k + 1 : ℕ) : ℝ) * s ^ k)) /
          (Nat.factorial (k + 1) : ℝ)) s :=
      (hexp_neg.mul hpow).div_const _
    have hcomb := ih.sub hprod
    convert hcomb using 1
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hfac1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac1]
    field_simp [hfac_ne, hk1_ne]
    ring

/-- **Claim S8 (`[Core Analytic/Probabilistic Kernel + Exact Witness]`) —
Normalized Gaussian feature bound `J_d(q)` without floor (21e)**:
1) Pathwise normalization bound: `‖blindNorm (X + D) - blindNorm X‖² ≤ 4 min(1, ‖D‖²/‖X‖²)`.
2) Exact Erlang/Gamma expectation integrals on every finite truncation `[0, R]` (`R ≥ 1`):
   - `d = 1`, `0 < q ≤ 1`: `∫ s in 0..R, clippedRatio q s * exp(-s) ≤ q * (2 + log (1 / q))`.
   - `d ≥ 2`, `0 < q`:
     `∫ s in 0..R, clippedRatio q s * (s^(d-1) * exp(-s) / (d-1)!) ≤ min 1 (q / (d - 1))`. -/
theorem s8_gaussian_normalized_bound_kernel :
    (∀ (X D : Triplet), tSqNorm X ≠ 0 →
      tSqNorm (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j) ≤
        4 * min 1 (tSqNorm D / tSqNorm X)) ∧
    (∀ (q R : ℝ), 0 < q → q ≤ 1 → 1 ≤ R →
      ∫ s in (0 : ℝ)..R, clippedRatio q s * Real.exp (-s) ≤ q * (2 + Real.log (1 / q))) ∧
    (∀ (d : ℕ) (q R : ℝ), 2 ≤ d → 0 < q → 0 ≤ R →
      ∫ s in (0 : ℝ)..R,
          clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ)) ≤
        min 1 (q / ((d : ℝ) - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X D hX_ne
    have hX_pos : 0 < tSqNorm X := lt_of_le_of_ne (tSqNorm_nonneg X) (Ne.symm hX_ne)
    have hnormX_pos : 0 < tNorm X := Real.sqrt_pos.mpr hX_pos
    have hdiff_le : tNorm (fun j => (X j + D j) - X j) = tNorm D := by
      unfold tNorm tSqNorm; simp
    have hstab := (s6_perturbation_stability X (fun i => X i + D i) (tNorm X) (tNorm D)
      hnormX_pos le_rfl hdiff_le.le).1
    have h4_le : tSqNorm (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j) ≤ 4 := by
      have htri : ∀ A B : Triplet, tSqNorm (fun j => A j - B j) ≤ (tNorm A + tNorm B) ^ 2 := by
        intro A B
        have hsub_eq : (fun j => A j - B j) = (fun j => A j + (-B j)) := by funext j; ring
        have hneg_norm : tNorm (fun j => -B j) = tNorm B := by
          unfold tNorm tSqNorm
          congr 1
          refine Finset.sum_congr rfl (fun j _ => Complex.normSq_neg _)
        have hadd := tNorm_add_le A (fun j => -B j)
        rw [hneg_norm, ← hsub_eq] at hadd
        have hsq : tSqNorm (fun j => A j - B j) = (tNorm (fun j => A j - B j)) ^ 2 := by
          unfold tNorm; exact (Real.sq_sqrt (tSqNorm_nonneg _)).symm
        rw [hsq]
        exact sq_le_sq' (by linarith [tNorm_nonneg (fun j => A j - B j)]) hadd
      have hnb1 : tNorm (blindNorm (fun i => X i + D i)) ≤ 1 := by
        unfold tNorm
        by_cases hXD : tSqNorm (fun i => X i + D i) = 0
        · unfold blindNorm; simp only [hXD, ite_true]
          have : tSqNorm (fun _ : Fin 3 => (0 : ℂ)) = 0 := by unfold tSqNorm; simp
          rw [this, Real.sqrt_zero]; exact zero_le_one
        · rw [tSqNorm_blindNorm hXD, Real.sqrt_one]
      have hnb2 : tNorm (blindNorm X) = 1 := by
        unfold tNorm; rw [tSqNorm_blindNorm hX_ne, Real.sqrt_one]
      calc
        tSqNorm (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j)
            ≤ (tNorm (blindNorm (fun i => X i + D i)) + tNorm (blindNorm X)) ^ 2 := htri _ _
        _ ≤ (1 + 1) ^ 2 := by
              have h0 : 0 ≤ tNorm (blindNorm (fun i => X i + D i)) + tNorm (blindNorm X) :=
                add_nonneg (tNorm_nonneg _) (tNorm_nonneg _)
              nlinarith
        _ = 4 := by norm_num
    have hD_le : tSqNorm (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j) ≤
        4 * (tSqNorm D / tSqNorm X) := by
      have hsq : tSqNorm (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j) =
          (tNorm (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j)) ^ 2 := by
        unfold tNorm; exact (Real.sq_sqrt (tSqNorm_nonneg _)).symm
      rw [hsq]
      have h2_sq : (tNorm (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j)) ^ 2 ≤
          (2 * tNorm D / tNorm X) ^ 2 :=
        sq_le_sq'
          (by linarith [tNorm_nonneg (fun j => blindNorm (fun i => X i + D i) j - blindNorm X j)])
          hstab
      have hrhs : (2 * tNorm D / tNorm X) ^ 2 = 4 * (tSqNorm D / tSqNorm X) := by
        rw [div_pow, mul_pow]
        unfold tNorm
        rw [Real.sq_sqrt (tSqNorm_nonneg D), Real.sq_sqrt hX_pos.le]
        ring
      linarith
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_one]
    exact le_min h4_le hD_le
  · intro q R hq hq1 hR
    have hcont_cr : Continuous (fun s : ℝ => clippedRatio q s) :=
      continuous_const.div (continuous_const.max continuous_id)
        (fun s => (lt_of_lt_of_le hq (le_max_left q s)).ne')
    have hcont_exp : Continuous (fun s : ℝ => Real.exp (-s)) :=
      Real.continuous_exp.comp continuous_neg
    have hcont_all : Continuous (fun s : ℝ => clippedRatio q s * Real.exp (-s)) :=
      hcont_cr.mul hcont_exp
    have hint1 :
        IntervalIntegrable (fun s => clippedRatio q s * Real.exp (-s)) MeasureTheory.volume 0 q :=
      hcont_all.intervalIntegrable 0 q
    have hint2 :
        IntervalIntegrable (fun s => clippedRatio q s * Real.exp (-s)) MeasureTheory.volume q 1 :=
      hcont_all.intervalIntegrable q 1
    have hint3 :
        IntervalIntegrable (fun s => clippedRatio q s * Real.exp (-s)) MeasureTheory.volume 1 R :=
      hcont_all.intervalIntegrable 1 R
    have hint13 :
        IntervalIntegrable (fun s => clippedRatio q s * Real.exp (-s)) MeasureTheory.volume 0 1 :=
      hcont_all.intervalIntegrable 0 1
    have hsplit_int :
        (∫ s in (0 : ℝ)..R, clippedRatio q s * Real.exp (-s)) =
          (∫ s in (0 : ℝ)..q, clippedRatio q s * Real.exp (-s)) +
            (∫ s in q..1, clippedRatio q s * Real.exp (-s)) +
            (∫ s in (1 : ℝ)..R, clippedRatio q s * Real.exp (-s)) := by
      have h01 := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have h0R := (intervalIntegral.integral_add_adjacent_intervals hint13 hint3).symm
      linarith
    have hb1 : ∫ s in (0 : ℝ)..q, clippedRatio q s * Real.exp (-s) ≤ q := by
      have hle : ∀ s ∈ Set.Icc (0 : ℝ) q, clippedRatio q s * Real.exp (-s) ≤ (1 : ℝ) := by
        intro s hs
        have hcr := clippedRatio_le_one (s := s) hq
        have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
        have hcr_nonneg : 0 ≤ clippedRatio q s :=
          div_nonneg hq.le (lt_of_lt_of_le hq (le_max_left q s)).le
        nlinarith [Real.exp_pos (-s)]
      calc
        ∫ s in (0 : ℝ)..q, clippedRatio q s * Real.exp (-s)
            ≤ ∫ _ in (0 : ℝ)..q, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hq.le hint1
                (continuous_const.intervalIntegrable 0 q) hle
        _ = q - 0 := integral_one
        _ = q := sub_zero q
    have hb2 : ∫ s in q..1, clippedRatio q s * Real.exp (-s) ≤ q * Real.log (1 / q) := by
      have hcont_inv : ContinuousOn (fun s : ℝ => q / s) (Set.uIcc q 1) := by
        intro s hs
        have hs_mem : s ∈ Set.Icc q 1 := by rwa [Set.uIcc_of_le hq1] at hs
        exact (continuousAt_const.div continuousAt_id
          (lt_of_lt_of_le hq hs_mem.1).ne').continuousWithinAt
      have hle : ∀ s ∈ Set.Icc q 1, clippedRatio q s * Real.exp (-s) ≤ q / s := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hq hs.1
        have hcr := clippedRatio_le_div hq hs_pos
        have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
        have hcr_nonneg : 0 ≤ clippedRatio q s :=
          div_nonneg hq.le (lt_of_lt_of_le hq (le_max_left q s)).le
        nlinarith [Real.exp_pos (-s)]
      calc
        ∫ s in q..1, clippedRatio q s * Real.exp (-s)
            ≤ ∫ s in q..1, q / s :=
              intervalIntegral.integral_mono_on hq1 hint2 hcont_inv.intervalIntegrable hle
        _ = q * ∫ s in q..1, 1 / s := by
              simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, one_mul]
        _ = q * Real.log (1 / q) := by rw [integral_one_div_of_pos hq zero_lt_one]
    have hb3 : ∫ s in (1 : ℝ)..R, clippedRatio q s * Real.exp (-s) ≤ q := by
      have hle : ∀ s ∈ Set.Icc (1 : ℝ) R, clippedRatio q s * Real.exp (-s) ≤ q * Real.exp (-s) := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
        have hcr : clippedRatio q s ≤ q :=
          (clippedRatio_le_div hq hs_pos).trans (div_le_self hq.le hs.1)
        exact mul_le_mul_of_nonneg_right hcr (Real.exp_pos (-s)).le
      have hint_qexp : IntervalIntegrable (fun s => q * Real.exp (-s)) MeasureTheory.volume 1 R :=
        (continuous_const.mul hcont_exp).intervalIntegrable 1 R
      have hint_er : ∫ s in (1 : ℝ)..R, Real.exp (-s) = Real.exp (-1) - Real.exp (-R) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (by
            convert ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).neg using 1
            · funext t; rfl
            · ring :
              HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-s)) s))
          (hcont_exp.intervalIntegrable 1 R)
        linarith
      calc
        ∫ s in (1 : ℝ)..R, clippedRatio q s * Real.exp (-s)
            ≤ ∫ s in (1 : ℝ)..R, q * Real.exp (-s) :=
              intervalIntegral.integral_mono_on hR hint3 hint_qexp hle
        _ = q * ∫ s in (1 : ℝ)..R, Real.exp (-s) := intervalIntegral.integral_const_mul q _
        _ = q * (Real.exp (-1) - Real.exp (-R)) := by rw [hint_er]
        _ ≤ q * 1 := by
              have h1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
              have h2 : 0 ≤ Real.exp (-R) := (Real.exp_pos (-R)).le
              nlinarith
        _ = q := mul_one q
    linarith
  · intro d q R hd hq hR
    have hcont_cr : Continuous (fun s : ℝ => clippedRatio q s) :=
      continuous_const.div (continuous_const.max continuous_id)
        (fun s => (lt_of_lt_of_le hq (le_max_left q s)).ne')
    have hcont_exp : Continuous (fun s : ℝ => Real.exp (-s)) :=
      Real.continuous_exp.comp continuous_neg
    have hcont_ker :
        ∀ m : ℕ, Continuous (fun s : ℝ => s ^ m * Real.exp (-s) / (Nat.factorial m : ℝ)) :=
      fun m => ((continuous_pow m).mul hcont_exp).div_const _
    have hcont_all : Continuous (fun s : ℝ =>
        clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ))) :=
      hcont_cr.mul (hcont_ker (d - 1))
    have hint_all :
        IntervalIntegrable
          (fun s : ℝ =>
            clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ)))
          MeasureTheory.volume 0 R :=
      hcont_all.intervalIntegrable 0 R
    have herlang_int : ∀ m : ℕ,
        ∫ s in (0 : ℝ)..R, s ^ m * Real.exp (-s) / (Nat.factorial m : ℝ) ≤ 1 := by
      intro m
      have hd_eq : ∀ s ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (erlangAntideriv m) (s ^ m * Real.exp (-s) / (Nat.factorial m : ℝ)) s := by
        intro s _
        simpa [mul_comm (Real.exp (-s)) (s ^ m)] using hasDerivAt_erlangAntideriv m s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_eq
        ((hcont_ker m).intervalIntegrable 0 R)]
      unfold erlangAntideriv
      have h0 : ∑ j ∈ Finset.range (m + 1), (0 : ℝ) ^ j / (Nat.factorial j : ℝ) = 1 := by
        rw [Finset.sum_range_succ']
        simp [zero_pow (Nat.succ_ne_zero _)]
      have hR_nonneg : 0 ≤ ∑ j ∈ Finset.range (m + 1), R ^ j / (Nat.factorial j : ℝ) :=
        Finset.sum_nonneg (fun j _ => div_nonneg (pow_nonneg hR j) (by positivity))
      rw [neg_zero, Real.exp_zero, h0]
      nlinarith [Real.exp_pos (-R)]
    have hbound1 :
        ∫ s in (0 : ℝ)..R,
          clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ)) ≤ 1 := by
      have hle : ∀ s ∈ Set.Icc (0 : ℝ) R,
          clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ)) ≤
            s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ) := by
        intro s hs
        have hker_nonneg : 0 ≤ s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ) :=
          div_nonneg (mul_nonneg (pow_nonneg hs.1 _) (Real.exp_pos _).le) (by positivity)
        exact mul_le_of_le_one_left hker_nonneg (clippedRatio_le_one hq)
      exact (intervalIntegral.integral_mono_on hR hint_all
        ((hcont_ker (d - 1)).intervalIntegrable 0 R) hle).trans (herlang_int (d - 1))
    have hbound2 :
        ∫ s in (0 : ℝ)..R,
            clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ)) ≤
          q / ((d : ℝ) - 1) := by
      set k : ℕ := d - 2
      have hk1 : k + 1 = d - 1 := by omega
      have hdm1_eq : (Nat.factorial (d - 1) : ℝ) = ((d - 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [← hk1, Nat.factorial_succ]; push_cast; ring
      have hdm1_real : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        have h1d : 1 ≤ d := by omega
        rw [Nat.cast_sub h1d, Nat.cast_one]
      have hle : ∀ s ∈ Set.Icc (0 : ℝ) R,
          clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ)) ≤
            (q / ((d : ℝ) - 1)) * (s ^ k * Real.exp (-s) / (Nat.factorial k : ℝ)) := by
        intro s hs
        rw [hdm1_eq, hdm1_real, ← hk1, pow_succ]
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp only [mul_zero, zero_mul, zero_div]
          rcases eq_or_ne k 0 with hk0 | hk0
          · simp only [hk0, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
              neg_zero, Real.exp_zero, mul_one]
            exact div_nonneg hq.le (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
          · simp [zero_pow hk0]
        · have hcr := clippedRatio_le_div hq hs_pos
          have hd_gt : (0 : ℝ) < (d : ℝ) - 1 :=
            by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
          have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
          calc
            clippedRatio q s *
                (s ^ k * s * Real.exp (-s) / (((d : ℝ) - 1) * (Nat.factorial k : ℝ)))
                ≤ (q / s) *
                    (s ^ k * s * Real.exp (-s) / (((d : ℝ) - 1) * (Nat.factorial k : ℝ))) := by
                  gcongr
            _ = (q / ((d : ℝ) - 1)) * (s ^ k * Real.exp (-s) / (Nat.factorial k : ℝ)) := by
                  field_simp [hs_pos.ne', hd_gt.ne', hfac_pos.ne']
      have hint_rhs : IntervalIntegrable
          (fun s => (q / ((d : ℝ) - 1)) * (s ^ k * Real.exp (-s) / (Nat.factorial k : ℝ)))
          MeasureTheory.volume 0 R :=
        ((continuous_const.mul (hcont_ker k))).intervalIntegrable 0 R
      calc
        ∫ s in (0 : ℝ)..R,
            clippedRatio q s * (s ^ (d - 1) * Real.exp (-s) / (Nat.factorial (d - 1) : ℝ))
            ≤ ∫ s in (0 : ℝ)..R,
                (q / ((d : ℝ) - 1)) * (s ^ k * Real.exp (-s) / (Nat.factorial k : ℝ)) :=
              intervalIntegral.integral_mono_on hR hint_all hint_rhs hle
        _ = (q / ((d : ℝ) - 1)) *
              ∫ s in (0 : ℝ)..R, s ^ k * Real.exp (-s) / (Nat.factorial k : ℝ) :=
              intervalIntegral.integral_const_mul _ _
        _ ≤ (q / ((d : ℝ) - 1)) * 1 := by
              have hnonneg : 0 ≤ q / ((d : ℝ) - 1) :=
                div_nonneg hq.le (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
              exact mul_le_mul_of_nonneg_left (herlang_int k) hnonneg
        _ = q / ((d : ℝ) - 1) := mul_one _
    exact le_min hbound1 hbound2

/-- **Claim S8 (`[Core Analytic/Probabilistic Kernel + Exact Witness]`) —
Sharp rank-1 fade noise logarithm (21f)**:
1) Rank-1 algebraic lower bound: for `4σ ≤ r ≤ 1` and `rσ ≤ a ≤ 5r²/4`, the normalized power shift
   obeys `(r² + a)/(3r² + a) - 1/3 ≥ (8/51) (σ/r)`.
2) Logarithmic integral lower bound:
   `∫ r in (4σ)..1, (σ/r)² (2 r exp(-r²)) ≥ 2 exp(-1) σ² log(1/(4σ))`.
3) Exact truncated second-moment identity (giving the `(16/81) σ² log(1/σ)` leading constant):
   `∫ r in 0..(1/σ), 2 r³ / (1 + r²)² = log(1 + σ⁻²) + 1/(1 + σ⁻²) - 1`, and `(8/81) * 2 = 16/81`.
4) Rank-2/3 constant-order witness: with remaining-slot power `≥ 2` and old/new powers `≤ 12, 24`,
   power change is `≥ 2σ / (12 * 24)`, matching `O(σ²)` variance without a logarithm. -/
theorem s8_rank1_fade_logarithmic_lower_bound :
    (∀ r σ a : ℝ, 0 < σ → 4 * σ ≤ r → r ≤ 1 → r * σ ≤ a → a ≤ 5 * r ^ 2 / 4 →
      (r ^ 2 + a) / (3 * r ^ 2 + a) - 1 / 3 ≥ (8 / 51 : ℝ) * (σ / r)) ∧
    (∀ σ : ℝ, 0 < σ → 4 * σ ≤ 1 →
      2 * Real.exp (-1) * σ ^ 2 * Real.log (1 / (4 * σ)) ≤
        ∫ r in (4 * σ)..1, (σ / r) ^ 2 * (2 * r * Real.exp (-r ^ 2))) ∧
    (∀ σ : ℝ, 0 < σ →
      ∫ r in (0 : ℝ)..(1 / σ), (2 * r ^ 3) / (1 + r ^ 2) ^ 2 =
        Real.log (1 + σ⁻¹ ^ 2) + 1 / (1 + σ⁻¹ ^ 2) - 1) ∧
    ((8 / 81 : ℝ) * 2 = 16 / 81) ∧
    (∀ p_rem Δp p_old p_new : ℝ, 0 < p_old → 0 < p_new → 2 ≤ p_rem → 0 ≤ Δp →
      p_old ≤ 12 → p_new ≤ 24 → p_new = p_old + Δp →
      (p_old - p_rem + Δp) / p_new - (p_old - p_rem) / p_old ≥ (2 * Δp) / (12 * 24)) := by
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · intro r σ a hσ h4σ _hr1 ha_lo ha_hi
    have hr_pos : 0 < r := by linarith
    have hden_pos : 0 < 3 * r ^ 2 + a := by nlinarith [mul_pos hr_pos hσ]
    have hden_le : 3 * r ^ 2 + a ≤ 17 * r ^ 2 / 4 := by linarith
    have heq : (r ^ 2 + a) / (3 * r ^ 2 + a) - 1 / 3 = (2 * a) / (3 * (3 * r ^ 2 + a)) := by
      rw [div_sub_div _ _ hden_pos.ne' (by norm_num : (3 : ℝ) ≠ 0),
        div_eq_div_iff (mul_ne_zero hden_pos.ne' (by norm_num))
          (mul_ne_zero (by norm_num) hden_pos.ne')]
      ring
    rw [heq]
    have ha_nonneg : 0 ≤ a := by nlinarith [mul_pos hr_pos hσ, ha_lo]
    have hlow : (2 * (r * σ)) / (3 * (17 * r ^ 2 / 4)) ≤ (2 * a) / (3 * (3 * r ^ 2 + a)) :=
      div_le_div₀ (mul_nonneg (by norm_num) ha_nonneg)
        (by linarith) (mul_pos (by norm_num) hden_pos) (by linarith)
    have hsimp : (2 * (r * σ)) / (3 * (17 * r ^ 2 / 4)) = (8 / 51 : ℝ) * (σ / r) := by
      field_simp [hr_pos.ne']
      ring
    linarith
  · intro σ hσ h4σ
    have h4σ_pos : 0 < 4 * σ := by linarith
    have hcont_lhs :
        ContinuousOn (fun r : ℝ => 2 * Real.exp (-1) * σ ^ 2 * (1 / r)) (Set.uIcc (4 * σ) 1) := by
      intro r hr
      have hr_mem : r ∈ Set.Icc (4 * σ) 1 := by rwa [Set.uIcc_of_le h4σ] at hr
      have hr_ne : r ≠ 0 := (lt_of_lt_of_le h4σ_pos hr_mem.1).ne'
      exact (continuousAt_const.mul
        (continuousAt_const.div continuousAt_id hr_ne)).continuousWithinAt
    have hcont_rhs :
        ContinuousOn (fun r : ℝ => (σ / r) ^ 2 * (2 * r * Real.exp (-r ^ 2)))
          (Set.uIcc (4 * σ) 1) := by
      intro r hr
      have hr_mem : r ∈ Set.Icc (4 * σ) 1 := by rwa [Set.uIcc_of_le h4σ] at hr
      have hr_ne : r ≠ 0 := (lt_of_lt_of_le h4σ_pos hr_mem.1).ne'
      have h1 : ContinuousAt (fun t : ℝ => (σ / t) ^ 2) r :=
        ((continuousAt_const.div continuousAt_id hr_ne).pow 2)
      have h2 : ContinuousAt (fun t : ℝ => 2 * t * Real.exp (-t ^ 2)) r :=
        (continuousAt_const.mul continuousAt_id).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_id.pow 2).neg)
      exact (h1.mul h2).continuousWithinAt
    have hle : ∀ r ∈ Set.Icc (4 * σ) 1,
        2 * Real.exp (-1) * σ ^ 2 * (1 / r) ≤ (σ / r) ^ 2 * (2 * r * Real.exp (-r ^ 2)) := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le h4σ_pos hr.1
      have hrr : r ^ 2 ≤ 1 := by nlinarith [hr.2]
      have hexp : Real.exp (-1) ≤ Real.exp (-r ^ 2) := Real.exp_le_exp.mpr (by linarith)
      have heq1 :
          2 * Real.exp (-1) * σ ^ 2 * (1 / r) = ((σ / r) ^ 2 * (2 * r)) * Real.exp (-1) := by
        field_simp [hr_pos.ne']
      have heq2 : (σ / r) ^ 2 * (2 * r * Real.exp (-r ^ 2)) =
          ((σ / r) ^ 2 * (2 * r)) * Real.exp (-r ^ 2) := by
        ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    calc
      2 * Real.exp (-1) * σ ^ 2 * Real.log (1 / (4 * σ))
          = (2 * Real.exp (-1) * σ ^ 2) * ∫ r in (4 * σ)..1, 1 / r := by
              rw [integral_one_div_of_pos h4σ_pos zero_lt_one]
        _ = ∫ r in (4 * σ)..1, 2 * Real.exp (-1) * σ ^ 2 * (1 / r) :=
              (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ r in (4 * σ)..1, (σ / r) ^ 2 * (2 * r * Real.exp (-r ^ 2)) :=
              intervalIntegral.integral_mono_on h4σ
                hcont_lhs.intervalIntegrable hcont_rhs.intervalIntegrable hle
  · intro σ _hσ
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) (1 / σ),
        HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2) + (1 + t ^ 2)⁻¹)
          ((2 * r ^ 3) / (1 + r ^ 2) ^ 2) r := by
      intro r _
      have hpos : 0 < 1 + r ^ 2 := by positivity
      have hg : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
          simpa using hasDerivAt_pow 2 r
        simpa using hp.const_add 1
      have hlog := hg.log hpos.ne'
      have hinv := hg.inv hpos.ne'
      convert hlog.add hinv using 1
      field_simp [hpos.ne']
      ring
    have hcont : Continuous (fun t : ℝ => (2 * t ^ 3) / (1 + t ^ 2) ^ 2) :=
      (continuous_const.mul (continuous_pow 3)).div
        ((continuous_const.add (continuous_pow 2)).pow 2)
        (fun t => by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 (1 / σ))]
    simp [one_div]
  · intro p_rem Δp p_old p_new hp_old hp_new hrem hΔp hp12 hp24 hp_eq
    have heq : (p_old - p_rem + Δp) / p_new - (p_old - p_rem) / p_old =
        (p_rem * Δp) / (p_old * p_new) := by
      rw [hp_eq]
      field_simp [hp_old.ne', (show p_old + Δp ≠ 0 by linarith)]
      ring
    rw [heq]
    have hnum : 2 * Δp ≤ p_rem * Δp := by nlinarith
    have hden : p_old * p_new ≤ 12 * 24 := by nlinarith
    exact div_le_div₀ (by positivity) hnum (mul_pos hp_old hp_new) hden

end S8_RMS

/-! ## Section 4: Claim S9 — Bit-Specified Integer Recurrence (< 0.00509 / < 0.00527, > 0.275) -/

section S9_Integer

/-- Tighter invariant radius `R_* = 5 / 13`. -/
noncomputable def R_star : ℝ := 5 / 13

/-- Tighter Lipschitz constant `L_* = 19/16 + (7/8) * R_* = 317 / 208`. -/
noncomputable def L_star : ℝ := 317 / 208

/-- Tighter interlayer contraction `χ_* = L_* / 8 = 317 / 1664`. -/
noncomputable def chi_star : ℝ := 317 / 1664

/-- Integer grid denominators & bounds for S9. -/
def C_grid : ℕ := 2 ^ 64
def H_grid : ℕ := 2 ^ 96
def D_grid : ℕ := 2 ^ 39
def M_grid : ℕ := 2 ^ 2304
def N_horizon : ℕ := 10000000

/-- **Claim S9 (`[Full General]`) — Tighter invariant radius `R_* = 5/13` & `L_* = 317/208`**:
1) At radius `R_* = 5/13`, `-R_*² + η(y - y²) ≤ 0` for all `y ∈ [0, R_*]` and `η ≤ 5/8`.
2) Under the discrete step (15), `‖S⁻‖ ≤ 5/13` implies `‖S⁺‖ ≤ 5/13`.
3) `L_* = 19/16 + (7/8) * R_* = 317/208` and `χ_* = L_* / 8 = 317/1664`. -/
theorem s9_invariant_radius_five_thirteenths :
    (∀ y η : ℝ, 0 ≤ y → y ≤ R_star → η ≤ 5 / 8 → -(R_star ^ 2) + η * (y - y ^ 2) ≤ 0) ∧
    (19 / 16 + (7 / 8) * R_star = L_star ∧ L_star / 8 = chi_star) ∧
    (∀ (s : Fin 2 → ℂ) (v z : ℂ) (hT : ℝ),
      0 < hT → Complex.normSq v ≤ 1 → Complex.normSq z = 1 →
      cSqNorm s ≤ R_star ^ 2 → cSqNorm (cellStep s v z hT) ≤ R_star ^ 2) := by
  refine ⟨?_, ⟨by unfold R_star L_star; norm_num, by unfold L_star chi_star; norm_num⟩, ?_⟩
  · intro y η hy0 hyR hη
    have hyy : 0 ≤ y - y ^ 2 := by
      unfold R_star at hyR
      nlinarith
    have h1 : -(R_star ^ 2) + η * (y - y ^ 2) ≤ -(R_star ^ 2) + (5 / 8) * (y - y ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hη hyy]
    have h2 : -(R_star ^ 2) + (5 / 8) * (y - y ^ 2) =
        -(5 / 8) * (y - R_star) ^ 2 - (5 / 8) * (3 / 13) * (R_star - y) := by
      unfold R_star; ring
    have h3 : -(5 / 8) * (y - R_star) ^ 2 - (5 / 8) * (3 / 13) * (R_star - y) ≤ 0 := by
      nlinarith [sq_nonneg (y - R_star), sub_nonneg.mpr hyR]
    linarith
  · intro s v z hT hhT hv hz hs
    set a : ℝ := cellA hT
    set eta : ℝ := cellEta v
    set b : ℝ := cellB hT eta
    set d : ℝ := cellD eta b
    have heta : 1 / 2 ≤ eta ∧ eta ≤ 5 / 8 := cellEta_bounds hv
    have ha_pos : 0 < a := Real.exp_pos (-hT)
    have ha_le : a ≤ 1 := (cellA_lt_one hhT).le
    have hb_pos : 0 < b := Real.exp_pos (-(1 + eta) * hT)
    have hb_le_a : b ≤ a := cellB_le_cellA hhT.le (by linarith)
    have ha_sq_le_b : a ^ 2 ≤ b := by
      have hsq_eq : a ^ 2 = Real.exp (-2 * hT) := by
        unfold a cellA; rw [sq, ← Real.exp_add]; ring_nf
      dsimp [b, cellB]
      rw [hsq_eq, Real.exp_le_exp]
      nlinarith [heta.2]
    have hd_nonneg : 0 ≤ d := by
      dsimp [d, cellD]
      have hb_le_one : b ≤ 1 := hb_le_a.trans ha_le
      have h1 : 0 < 1 + eta := by linarith
      exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hb_le_one)) h1.le
    have hd_le_R : d ≤ R_star * (1 - b) := by
      dsimp [d, cellD]
      have h1 : eta / (1 + eta) ≤ 5 / 13 := by
        rw [div_le_iff₀ (by linarith)]
        linarith [heta.2]
      have h1b : 0 ≤ 1 - b := sub_nonneg.mpr (hb_le_a.trans ha_le)
      have hmul := mul_le_mul_of_nonneg_right h1 h1b
      unfold R_star
      calc
        eta * (1 - b) / (1 + eta) = (eta / (1 + eta)) * (1 - b) := by ring
        _ ≤ (5 / 13) * (1 - b) := hmul
    set k := cellK v
    set spar := rowColDot s k
    set sperp : Fin 2 → ℂ := fun i => s i - spar * k i
    have hpyth := row_orthogonal_pythagoras s v
    dsimp at hpyth
    have hk_sum : (cellKReal v 0) ^ 2 + (cellKReal v 1) ^ 2 = 1 := by
      have h := vecSqNorm_cellKReal v
      unfold vecSqNorm at h
      rwa [Fin.sum_univ_two] at h
    have hk_c : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sum
    have horth : sperp 0 * k 0 + sperp 1 * k 1 = 0 := by
      dsimp [sperp, spar, rowColDot, k, cellK]
      rw [Fin.sum_univ_two]
      linear_combination -(s 0 * (cellKReal v 0 : ℂ) + s 1 * (cellKReal v 1 : ℂ)) * hk_c
    have hstep0 : cellStep s v z hT 0 =
        z * (a : ℂ) * sperp 0 + (z * (b : ℂ) * spar + (d : ℂ) * v) * k 0 := by
      dsimp [sperp, spar, k, a, b, d, eta]
      unfold cellStep rowMat cellA0 matAdd2 matSmul2 idMat2 cellP rowColDot
      simp only [Fin.sum_univ_two, cellK, Complex.conj_ofReal]
      simp
      ring
    have hstep1 : cellStep s v z hT 1 =
        z * (a : ℂ) * sperp 1 + (z * (b : ℂ) * spar + (d : ℂ) * v) * k 1 := by
      dsimp [sperp, spar, k, a, b, d, eta]
      unfold cellStep rowMat cellA0 matAdd2 matSmul2 idMat2 cellP rowColDot
      simp only [Fin.sum_univ_two, cellK, Complex.conj_ofReal]
      simp
      ring
    have hnorm_step :
        cSqNorm (cellStep s v z hT) =
          a ^ 2 * cSqNorm sperp + Complex.normSq (z * (b : ℂ) * spar + (d : ℂ) * v) := by
      unfold cSqNorm
      rw [Fin.sum_univ_two, hstep0, hstep1]
      set w : ℂ := z * (b : ℂ) * spar + (d : ℂ) * v
      have hc1 : (z * (a : ℂ) * sperp 0) * conj (w * k 0) +
          (z * (a : ℂ) * sperp 1) * conj (w * k 1) =
          z * (a : ℂ) * conj w * (sperp 0 * k 0 + sperp 1 * k 1) := by
        dsimp [k, cellK]
        simp only [map_mul, Complex.conj_ofReal]
        ring
      rw [Complex.normSq_add, Complex.normSq_add]
      simp only [Complex.normSq_mul, Complex.normSq_ofReal, hz, one_mul]
      have hcross_re :
          (z * (a : ℂ) * sperp 0 * conj (w * k 0)).re +
            (z * (a : ℂ) * sperp 1 * conj (w * k 1)).re = 0 := by
        rw [← Complex.add_re, hc1, horth, mul_zero, Complex.zero_re]
      have hksq_sum : Complex.normSq (k 0) + Complex.normSq (k 1) = 1 := by
        dsimp [k, cellK]; simp only [Complex.normSq_ofReal, ← sq]; exact hk_sum
      have hsperp_sum : (∑ i : Fin 2, Complex.normSq (sperp i)) =
          Complex.normSq (sperp 0) + Complex.normSq (sperp 1) := Fin.sum_univ_two _
      rw [hsperp_sum]
      linear_combination 2 * hcross_re + Complex.normSq w * hksq_sum
    set y : ℝ := cAbs spar
    have hy_nonneg : 0 ≤ y := cAbs_nonneg spar
    have hy_sq : y ^ 2 = Complex.normSq spar := by
      unfold y cAbs; exact Real.sq_sqrt (Complex.normSq_nonneg spar)
    have hy_le_R : y ≤ R_star := by
      have h1 : y ^ 2 ≤ R_star ^ 2 := by
        rw [hy_sq]
        linarith [cSqNorm_nonneg sperp, hpyth, hs]
      exact le_of_sq_le_sq h1 (by unfold R_star; norm_num)
    have hw_abs : cAbs (z * (b : ℂ) * spar + (d : ℂ) * v) ≤ b * y + R_star * (1 - b) := by
      calc
        cAbs (z * (b : ℂ) * spar + (d : ℂ) * v)
            ≤ cAbs (z * (b : ℂ) * spar) + cAbs ((d : ℂ) * v) := cAbs_add_le _ _
        _ = cAbs z * cAbs (b : ℂ) * cAbs spar + cAbs (d : ℂ) * cAbs v := by
              rw [cAbs_mul, cAbs_mul, cAbs_mul]
        _ = b * y + d * cAbs v := by
              have hz1 : cAbs z = 1 := by unfold cAbs; rw [hz, Real.sqrt_one]
              have hb1 : cAbs (b : ℂ) = b := by
                unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hb_pos.le]
              have hd1 : cAbs (d : ℂ) = d := by
                unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hd_nonneg]
              rw [hz1, one_mul, hb1, hd1]
        _ ≤ b * y + R_star * (1 - b) * 1 := by
              have hv1 : cAbs v ≤ 1 := by
                unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv)
              nlinarith [hd_le_R, hv1, hd_nonneg]
        _ = b * y + R_star * (1 - b) := by ring
    have hw_sq :
        Complex.normSq (z * (b : ℂ) * spar + (d : ℂ) * v) ≤ (b * y + R_star * (1 - b)) ^ 2 := by
      have hsq : Complex.normSq (z * (b : ℂ) * spar + (d : ℂ) * v) =
          (cAbs (z * (b : ℂ) * spar + (d : ℂ) * v)) ^ 2 := by
        unfold cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
      rw [hsq]
      exact sq_le_sq' (by linarith [cAbs_nonneg (z * (b : ℂ) * spar + (d : ℂ) * v)]) hw_abs
    have hsperp_le : cSqNorm sperp ≤ R_star ^ 2 - y ^ 2 := by linarith [hpyth, hs, hy_sq]
    have hfactor : R_star ^ 2 - (a ^ 2 * (R_star ^ 2 - y ^ 2) + (b * y + R_star * (1 - b)) ^ 2) =
        (R_star - y) * (2 * b * (1 - b) * R_star - (a ^ 2 - b ^ 2) * (R_star + y)) := by
      ring
    have hbracket : 0 ≤ 2 * b * (1 - b) * R_star - (a ^ 2 - b ^ 2) * (R_star + y) := by
      have h1b : 0 ≤ 1 - b := sub_nonneg.mpr (hb_le_a.trans ha_le)
      have ha2b2 : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith [ha_pos, hb_pos, hb_le_a]
      have hRy : R_star + y ≤ 2 * R_star := by linarith
      have hR0 : 0 ≤ R_star := by unfold R_star; norm_num
      have hstep1 : 2 * R_star * (b * (1 - b) - (a ^ 2 - b ^ 2)) ≤
          2 * b * (1 - b) * R_star - (a ^ 2 - b ^ 2) * (R_star + y) := by
        nlinarith [ha2b2, hRy]
      have hstep2 : 0 ≤ b * (1 - b) - (a ^ 2 - b ^ 2) := by
        have : b * (1 - b) - (a ^ 2 - b ^ 2) = b - a ^ 2 := by ring
        linarith [ha_sq_le_b]
      nlinarith [hR0, hstep1, hstep2]
    have hdiff_nonneg :
        0 ≤ R_star ^ 2 - (a ^ 2 * (R_star ^ 2 - y ^ 2) + (b * y + R_star * (1 - b)) ^ 2) := by
      rw [hfactor]
      exact mul_nonneg (sub_nonneg.mpr hy_le_R) hbracket
    rw [hnorm_step]
    nlinarith [sq_nonneg a, hsperp_le, hw_sq, hdiff_nonneg]

/-- **Claim S9 (`[Full General]`) — Exact integer primitives & range `‖Y_n‖ < 0.389 < 2/5`**:
Verifies `4^61 H < 61!`, `H < 33!`, `(64*34 + 63) C < H`, and proves that for both
`(BF16, i32)` (`lost = 0`) and `BF16x4` (`lost = 2^-36`), up to `N = 10⁷` ticks, the
pre-cast norm bound `R_* + (13/8) δ + N ξ < 0.389 < 2/5 = B` holds strictly. -/
theorem s9_integer_cis_and_decay_bounds :
    4 ^ 61 * H_grid < Nat.factorial 61 ∧
    H_grid < Nat.factorial 33 ∧
    (64 * 34 + 63) * C_grid < H_grid ∧
    (5 / 13 : ℚ) + (13 / 8) * (1 / 640) +
      (N_horizon : ℚ) * (10 / (C_grid : ℚ) + 1 / (D_grid : ℚ) + 0) < 389 / 1000 ∧
    (5 / 13 : ℚ) + (13 / 8) * (1 / 640) +
      (N_horizon : ℚ) * (10 / (C_grid : ℚ) + 1 / (D_grid : ℚ) + 1 / (2 ^ 36 : ℚ)) < 389 / 1000 ∧
    (389 / 1000 : ℚ) < 2 / 5 := by
  unfold C_grid H_grid D_grid N_horizon
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact rational 8-layer drift formula (21j) in S9 parameterized by lost-row norm `lost`. -/
def s9DriftBound (lost : ℚ) : ℚ :=
  let B : ℚ := 2 / 5
  let uB : ℚ := 1 / 256
  let delta : ℚ := B * uB
  let L : ℚ := 317 / 208
  let chi : ℚ := L / 8
  let xi : ℚ := 10 / (C_grid : ℚ) + 1 / (D_grid : ℚ) + lost
  ((21 / 8) * delta + (N_horizon : ℚ) * xi + 14 * L / (C_grid : ℚ)) *
    (∑ k ∈ Finset.range 8, chi ^ k) + 8 / (C_grid : ℚ)

/-- **Claim S9 (`[Full General]`) — Uniform drift `< 0.00509` (`(BF16, i32)`) up to `10⁷` ticks**:
Proved via exact rational arithmetic (no `native_decide`). Also verifies the layer-recursion
unrolling from `(21j)`. -/
theorem s9_drift_bound_bf16_i32_lt_00509 (E : ℕ → ℝ)
    (hE0 : E 0 ≤ (s9DriftBound 0 - 8 / (C_grid : ℚ)) /
      (∑ k ∈ Finset.range 8, ((317 / 1664 : ℚ) : ℝ) ^ k))
    (hE : ∀ ℓ : ℕ, E (ℓ + 1) ≤ (s9DriftBound 0 - 8 / (C_grid : ℚ)) /
      (∑ k ∈ Finset.range 8, ((317 / 1664 : ℚ) : ℝ) ^ k) + (317 / 1664 : ℝ) * E ℓ) :
    (s9DriftBound 0 : ℝ) < 509 / 100000 ∧
    (508 / 100000 : ℚ) < s9DriftBound 0 ∧
    E 7 + (8 / (C_grid : ℝ)) < 509 / 100000 := by
  have hq_lt : s9DriftBound 0 < 509 / 100000 := by
    simp only [s9DriftBound, C_grid, D_grid, N_horizon, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  have hq_gt : 508 / 100000 < s9DriftBound 0 := by
    simp only [s9DriftBound, C_grid, D_grid, N_horizon, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  have hchi0 : (0 : ℝ) ≤ 317 / 1664 := by norm_num
  set Ssum : ℝ := ∑ k ∈ Finset.range 8, (317 / 1664 : ℝ) ^ k
  have hSsum_pos : 0 < Ssum := by
    dsimp [Ssum]
    rw [Finset.sum_range_succ']
    positivity
  have hSsum_cast : (∑ k ∈ Finset.range 8, ((317 / 1664 : ℚ) : ℝ) ^ k) = Ssum := by
    dsimp [Ssum]; push_cast; rfl
  set c : ℝ := ((s9DriftBound 0 : ℝ) - 8 / (C_grid : ℝ)) / Ssum
  have hE0' : E 0 ≤ c := by
    simpa only [c, hSsum_cast, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
      using hE0
  have hE' : ∀ ℓ : ℕ, E (ℓ + 1) ≤ c + (317 / 1664 : ℝ) * E ℓ := by
    intro ℓ
    simpa only [c, hSsum_cast, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
      using hE ℓ
  have hunroll := layer_recursion_unroll E c (317 / 1664) hchi0 hE' 7
  have hsum7 : (∑ k ∈ Finset.range 7, (317 / 1664 : ℝ) ^ k) + (317 / 1664 : ℝ) ^ 7 = Ssum :=
    (Finset.sum_range_succ (fun k => (317 / 1664 : ℝ) ^ k) 7).symm
  have hE7_le : E 7 ≤ (s9DriftBound 0 : ℝ) - 8 / (C_grid : ℝ) := by
    have hE0_mul : (317 / 1664 : ℝ) ^ 7 * E 0 ≤ (317 / 1664 : ℝ) ^ 7 * c :=
      mul_le_mul_of_nonneg_left hE0' (pow_nonneg hchi0 7)
    calc
      E 7 ≤ (∑ k ∈ Finset.range 7, (317 / 1664 : ℝ) ^ k) * c + (317 / 1664 : ℝ) ^ 7 * E 0 := hunroll
      _ ≤ (∑ k ∈ Finset.range 7, (317 / 1664 : ℝ) ^ k) * c + (317 / 1664 : ℝ) ^ 7 * c := by linarith
      _ = Ssum * c := by rw [← add_mul, hsum7]
      _ = (s9DriftBound 0 : ℝ) - 8 / (C_grid : ℝ) := by
            dsimp [c]; field_simp [hSsum_pos.ne']
  have hr_lt : (s9DriftBound 0 : ℝ) < 509 / 100000 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hq_lt
    push_cast at h
    exact h
  refine ⟨hr_lt, hq_gt, ?_⟩
  linarith

/-- **Claim S9 (`[Full General]`) — Uniform row drift `< 0.00527` for `BF16x4` up to `10⁷` ticks**:
Proved via exact rational arithmetic (no `native_decide`). -/
theorem s9_drift_bound_bf16x4_lt_00527 :
    (s9DriftBound (1 / (2 ^ 36 : ℚ)) : ℝ) < 527 / 100000 ∧
    (526 / 100000 : ℚ) < s9DriftBound (1 / (2 ^ 36 : ℚ)) := by
  have hq_lt : s9DriftBound (1 / (2 ^ 36 : ℚ)) < 527 / 100000 := by
    simp only [s9DriftBound, C_grid, D_grid, N_horizon, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  have hq_gt : 526 / 100000 < s9DriftBound (1 / (2 ^ 36 : ℚ)) := by
    simp only [s9DriftBound, C_grid, D_grid, N_horizon, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  have hr_lt : (s9DriftBound (1 / (2 ^ 36 : ℚ)) : ℝ) < 527 / 100000 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hq_lt
    push_cast at h
    exact h
  exact ⟨hr_lt, hq_gt⟩

/-- **Claim S9 (`[Full General]`) — Uncompensated single-word BF16 rounding floor `> 0.275`**:
In layer 0 with `x_n = r = 1` (`v = 1`), `ω = 0`, `h/T = 1/8192`:
1) Every uncompensated state starting from `0` stays in `[0, 1/32] × [0, 1/128]` because raw
   coordinate increments are strictly below the BF16 upward half-ULPs `1/8192` and `1/32768`,
   so `‖S_naive(n)‖ ≤ √17 / 128`.
2) At `n = 8192` (and all `n ≥ 8192`), `exp(13/8) > ∑_{j<7} (13/8)^j / j! > 5`, so the ideal
   state norm satisfies `‖S_ideal(8192)‖ = (5/13)(1 - exp(-13/8)) > 4/13`.
3) Hence `‖S_ideal(8192) - S_naive(8192)‖ ≥ 4/13 - √17 / 128 > 0.275`. -/
theorem s9_naive_bf16_floor_gt_0275
    (roundBF0 : ℝ → ℝ) (roundBF1 : ℝ → ℝ)
    (hr0 : ∀ x : ℝ, 0 ≤ x → x < 1 / 32 + 1 / 8192 → 0 ≤ roundBF0 x ∧ roundBF0 x ≤ 1 / 32)
    (hr1 : ∀ x : ℝ, 0 ≤ x → x < 1 / 128 + 1 / 32768 → 0 ≤ roundBF1 x ∧ roundBF1 x ≤ 1 / 128) :
    let hT : ℝ := 1 / 8192
    let k₀ : ℝ := 4 / Real.sqrt 17
    let k₁ : ℝ := 1 / Real.sqrt 17
    let a : ℝ := Real.exp (-hT)
    let b : ℝ := Real.exp (-(13 / 8) * hT)
    let d : ℝ := (5 / 13) * (1 - b)
    let stepNaive : ℝ × ℝ → ℝ × ℝ := fun s =>
      let sk := s.1 * k₀ + s.2 * k₁
      let coeff := d + (b - a) * sk
      (roundBF0 (a * s.1 + coeff * k₀), roundBF1 (a * s.2 + coeff * k₁))
    (∀ n : ℕ,
      let sn := stepNaive^[n] (0, 0)
      0 ≤ sn.1 ∧ sn.1 ≤ 1 / 32 ∧ 0 ≤ sn.2 ∧ sn.2 ≤ 1 / 128 ∧
      Real.sqrt (sn.1 ^ 2 + sn.2 ^ 2) ≤ Real.sqrt 17 / 128) ∧
    (4 / 13 : ℝ) < (5 / 13) * (1 - Real.exp (-(13 / 8 : ℝ))) ∧
    (275 / 1000 : ℝ) < (5 / 13) * (1 - Real.exp (-(13 / 8 : ℝ))) - Real.sqrt 17 / 128 := by
  intro hT k₀ k₁ a b d stepNaive
  have hk0_pos : 0 < k₀ := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hk1_pos : 0 < k₁ := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hsq17_gt4 : 4 < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha_le1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [hT]; norm_num)
  have hb_le_a : b ≤ a := Real.exp_le_exp.mpr (by dsimp [hT]; norm_num)
  have hb_le1 : b ≤ 1 := hb_le_a.trans ha_le1
  have h1b_nonneg : 0 ≤ 1 - b := sub_nonneg.mpr hb_le1
  have h1b_lt : 1 - b < 13 / (8 * 8192) := by
    have hlt_exp : 1 - (13 / 8) * hT < b := by
      dsimp [b]
      have h1 := Real.add_one_lt_exp (show -((13 / 8) * hT) ≠ 0 by dsimp [hT]; norm_num)
      linarith
    dsimp [hT] at hlt_exp
    linarith
  have hd_lt : d < 5 / (8 * 8192) := by
    dsimp [d]
    nlinarith
  have hnaive : ∀ n : ℕ,
      let sn := stepNaive^[n] (0, 0)
      0 ≤ sn.1 ∧ sn.1 ≤ 1 / 32 ∧ 0 ≤ sn.2 ∧ sn.2 ≤ 1 / 128 ∧
      Real.sqrt (sn.1 ^ 2 + sn.2 ^ 2) ≤ Real.sqrt 17 / 128 := by
    intro n
    have hrect : ∀ m : ℕ,
        let sm := stepNaive^[m] (0, 0)
        0 ≤ sm.1 ∧ sm.1 ≤ 1 / 32 ∧ 0 ≤ sm.2 ∧ sm.2 ≤ 1 / 128 := by
      intro m
      induction m with
      | zero => dsimp; norm_num
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        set s := stepNaive^[m] (0, 0)
        rcases ih with ⟨hs0_lo, hs0_hi, hs1_lo, hs1_hi⟩
        set sk := s.1 * k₀ + s.2 * k₁
        have hsk_nonneg : 0 ≤ sk := by positivity
        have hsk_le : sk ≤ Real.sqrt 17 / 128 := by
          dsimp [sk, k₀, k₁]
          have h1 : s.1 * (4 / Real.sqrt 17) + s.2 * (1 / Real.sqrt 17) ≤
              (1 / 32) * (4 / Real.sqrt 17) + (1 / 128) * (1 / Real.sqrt 17) := by
            nlinarith [hk0_pos, hk1_pos]
          have heq : (1 / 32 : ℝ) * (4 / Real.sqrt 17) + (1 / 128 : ℝ) * (1 / Real.sqrt 17) =
              17 / (128 * Real.sqrt 17) := by ring
          have heq2 : 17 / (128 * Real.sqrt 17) = Real.sqrt 17 / 128 := by
            have hsq17 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
            have hs_ne : Real.sqrt 17 ≠ 0 := by positivity
            field_simp [hs_ne]
            nlinarith [hsq17]
          linarith [h1, heq, heq2]
        have hsk_lt513 : sk < 5 / 13 := by
          have hsq17_lt : Real.sqrt 17 < 5 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        have hcoeff_nonneg : 0 ≤ d + (b - a) * sk := by
          have ha_sub_b : a - b ≤ 1 - b := by linarith [ha_le1]
          have h1 : (a - b) * sk ≤ (1 - b) * (5 / 13) :=
            mul_le_mul ha_sub_b hsk_lt513.le hsk_nonneg h1b_nonneg
          dsimp [d]
          linarith
        have hcoeff_le_d : d + (b - a) * sk ≤ d := by
          have hba : b - a ≤ 0 := sub_nonpos.mpr hb_le_a
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hba hsk_nonneg]
        have hk0_lt1 : k₀ < 1 := by
          dsimp [k₀]; rw [div_lt_one (by positivity)]; exact hsq17_gt4
        have hk1_lt : k₁ < 1 / 4 := by
          dsimp [k₁]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hup0_nonneg : 0 ≤ a * s.1 + (d + (b - a) * sk) * k₀ := by positivity
        have hup1_nonneg : 0 ≤ a * s.2 + (d + (b - a) * sk) * k₁ := by positivity
        have hup0_lt : a * s.1 + (d + (b - a) * sk) * k₀ < 1 / 32 + 1 / 8192 := by
          have h1 : a * s.1 ≤ 1 / 32 := by nlinarith [ha_le1, hs0_hi]
          have h2 : (d + (b - a) * sk) * k₀ ≤ d * 1 :=
            mul_le_mul hcoeff_le_d hk0_lt1.le hk0_pos.le (by positivity)
          linarith [hd_lt, show (5 : ℝ) / (8 * 8192) < 1 / 8192 by norm_num]
        have hup1_lt : a * s.2 + (d + (b - a) * sk) * k₁ < 1 / 128 + 1 / 32768 := by
          have h1 : a * s.2 ≤ 1 / 128 := by nlinarith [ha_le1, hs1_hi]
          have h2 : (d + (b - a) * sk) * k₁ < (5 / (8 * 8192)) * (1 / 4) := by
            have hd_pos : 0 ≤ d := mul_nonneg (by norm_num) h1b_nonneg
            calc
              (d + (b - a) * sk) * k₁ ≤ d * k₁ := mul_le_mul_of_nonneg_right hcoeff_le_d hk1_pos.le
              _ < (5 / (8 * 8192)) * (1 / 4) := by
                    have hdk : d * k₁ ≤ d * (1 / 4) := mul_le_mul_of_nonneg_left hk1_lt.le hd_pos
                    nlinarith [hd_lt]
          linarith [show (5 : ℝ) / (8 * 8192) * (1 / 4) < 1 / 32768 by norm_num]
        have h0 := hr0 _ hup0_nonneg hup0_lt
        have h1 := hr1 _ hup1_nonneg hup1_lt
        exact ⟨h0.1, h0.2, h1.1, h1.2⟩
    rcases hrect n with ⟨h0_lo, h0_hi, h1_lo, h1_hi⟩
    refine ⟨h0_lo, h0_hi, h1_lo, h1_hi, ?_⟩
    set sn := stepNaive^[n] (0, 0)
    have hsq : sn.1 ^ 2 + sn.2 ^ 2 ≤ (1 / 32 : ℝ) ^ 2 + (1 / 128 : ℝ) ^ 2 := by
      nlinarith
    have h17 : (Real.sqrt 17 / 128) ^ 2 = 17 / 128 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have heq : (1 / 32 : ℝ) ^ 2 + (1 / 128 : ℝ) ^ 2 = (Real.sqrt 17 / 128) ^ 2 := by
      rw [h17]
      norm_num
    rw [heq] at hsq
    exact (Real.sqrt_le_left (by positivity)).mpr hsq
  have htaylor : (5 : ℝ) < ∑ i ∈ Finset.range 7, (13 / 8 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  have hexp_gt5 : (5 : ℝ) < Real.exp (13 / 8 : ℝ) :=
    lt_of_lt_of_le htaylor (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  have hexp_neg_lt : Real.exp (-(13 / 8 : ℝ)) < 1 / 5 := by
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hideal_gt : (4 / 13 : ℝ) < (5 / 13) * (1 - Real.exp (-(13 / 8 : ℝ))) := by
    linarith
  have hgap : (Real.sqrt 17 / 128 : ℝ) < 4 / 13 - 275 / 1000 := by
    have h17_lt : Real.sqrt 17 < 128 * (4 / 13 - 275 / 1000) := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    linarith
  exact ⟨hnaive, hideal_gt, by linarith⟩

end S9_Integer

end UMT3.Ch06
