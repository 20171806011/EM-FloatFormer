/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# OC02 Tensor-Power Scaling, Double-Normalized Ceiling, Carathéodory Bound & Step-2 Exponent Separation
(`EMFFUnified/OC02TensorScaling.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-06 Wave 2 & Wave 3
(`modules/GUT_06_W2_oc02_k3_extremal_and_lean_bridge.md`,
 `modules/GUT_06_W3_normalized_oc02_step2_transition.md`,
 `certificates/check_gut06_w2_oc02_k3_extremal.py`,
 `certificates/check_gut06_w3_normalized_oc02.py`):
1. **Oblivious-Base `r`-Fold Tensor-Power Blow-Up & Normalized Invariance (`Section 1`, Theorem W2-5 / `M-041`)**:
   On any conditionally independent base table `Q_1` whose optimal and greedy trees are **non-adaptive
   (oblivious: fixed column subset / fixed column order)**, exact cross-copy additivity gives
   `O(Q_r) = r O_1`, `G(Q_r) = r G_1`, invariant ratio `ρ_0(Q_r) = ρ_0(Q_1)`, exact blow-up
   `c_sqrt(Q_r) = √r * c_sqrt(Q_1) → +∞` (refuting any unnormalized universal constant for `E_{ρ_0}(δ)`),
   and exact conservation of the entropy-normalized ratio `c_sqrt(Q_r) / √(r H_1) = c_sqrt(Q_1) / √H_1`.
   *(Scoped strictly to oblivious / fixed-policy bases per `CRIT-15-07`: genuinely adaptive base trees
   exhibit cross-copy synchronization subadditivity `O_2 < 2 O_1` and shift `ρ_2 ≠ ρ_1`.)*
2. **Double-Normalized Universal Ceiling & `Θ(√B_log)` Blow-Up (`Section 2`, Theorems W3-1a & W3-1b)**:
   Formalizes the algebraic core deriving the universal dimension-free ceiling
   `c_sqrt / √H_0 ≤ 2 √(2 (k_read B_log + 2))` and double-normalized constant
   `c_sqrt / √(H_0 (k_read B_log + 2)) ≤ 2 √2` from the `L^2` log-likelihood variance bound
   `E[ℓ_T^2] ≤ (k_read B_log + 2) H_0`, alongside the Archimedean divergence proving that any
   `Ω(√B_log)` rare-coincidence family refutes a `B_log`-free single-normalized ceiling.
3. **Carathéodory Polynomial Support Bound at `k_read = 3` (`Section 3`, Theorem W2-2)**:
   Proves the exact polynomial support-cardinality identity
   `d_rem(m) = (m - 1) + 2 + d_root(m) + d_opt(m) + 2 d_root(m) d_opt(m) = 6 m² + 19 m + 14`
   for all `m ≥ 1`, with verified sample values at `m ∈ {2, 3, 4, 8, 16}`.
4. **Critical Exponent Separation `δ^(1/2) < δ^(1/4)` on `(0, 1)` (`Section 4`, Theorem W3-2)**:
   Formalizes the exact separation between `√δ` and `√(√δ)` on `(0, 1)`, the divergence ratio
   `√(√δ) / √δ = 1 / √(√δ)`, and unbounded dominance `∀ M > 0, ∃ δ ∈ (0, 1), M √δ < √(√δ)`
   underlying the Step-2 quadratic-tangency cascade vs. interior re-tying transition.

Formalized cleanly under standard Lean foundations only (no unfinished proofs, no custom
postulates, no kernel-bypassing tactics, pure algebraic division cancellations).
-/

@[expose] public section

namespace EMFFUnified.OC02Scaling

/-! ## Section 1: Oblivious-Base `r`-Fold Tensor-Power Blow-Up & Normalized Invariance (`M-041`) -/

section TensorPowerScaling

/-- Summary invariants of an **oblivious (non-adaptive)** conditionally independent base table `Q_1`
whose optimal tree reads a fixed column subset and whose greedy tree follows a strictly
margin-separated fixed column order across all histories, so `Q_r := Q_1^{\otimes r}` preserves
exact additivity `O(Q_r) = r O_1`, `G(Q_r) = r G_1`, `H_0(Q_r) = r H_1`, `B_log(Q_r) = r B_1`,
and `c_sqrt(Q_r) = √r * c_1` for every `r ≥ 1`. -/
structure ObliviousBaseInvariants where
  /-- Optimal adaptive depth-`k_read` value `O_1` in `nats`. -/
  o1 : ℝ
  /-- Adversarial greedy depth-`k_read` value `G_1` in `nats`. -/
  g1 : ℝ
  /-- Target Shannon entropy `H_0(Q_1)` in `nats`. -/
  h1 : ℝ
  /-- Single-column log row-ratio cap `B_log(Q_1) = ln L_rat` in `nats`. -/
  b1 : ℝ
  /-- Tangent-cone `√δ` sensitivity constant `c_sqrt(Q_1)` in `√nats`. -/
  c1 : ℝ
  /-- Positivity of optimal value `O_1`. -/
  ho1_pos : 0 < o1
  /-- Positivity of target entropy `H_1`. -/
  hh1_pos : 0 < h1
  /-- Positivity of tangent sensitivity `c_1`. -/
  hc1_pos : 0 < c1
  /-- Nonnegativity of log row-ratio cap `B_1`. -/
  hb1_nn : 0 ≤ b1

/-- Unnormalized tangent `√δ` constant on the `r`-fold oblivious tensor power `Q_1^{\otimes r}`:
`c_sqrt(Q_r) = √r * c_1`. -/
noncomputable def tensorCSqrt (c1 : ℝ) (r : ℕ) : ℝ :=
  Real.sqrt (r : ℝ) * c1

/-- Additive target entropy on the `r`-fold tensor power `Q_1^{\otimes r}`:
`H_0(Q_r) = r * H_1`. -/
noncomputable def tensorEntropy (h1 : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) * h1

/-- Additive log row-ratio cap on the `r`-fold tensor power `Q_1^{\otimes r}`:
`B_log(Q_r) = r * B_1`. -/
noncomputable def tensorRowRatioLog (b1 : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) * b1

/-- Greedy-to-optimal ratio on the `r`-fold oblivious tensor power `Q_1^{\otimes r}`:
`ρ_0(Q_r) = (r * G_1) / (r * O_1)`. -/
noncomputable def tensorRatio (g1 o1 : ℝ) (r : ℕ) : ℝ :=
  ((r : ℝ) * g1) / ((r : ℝ) * o1)

/-- **Theorem 1a (`oc02_tensor_ratio_invariant`)**:
For every copy count `r ≥ 1` and positive optimal gain `O_1 > 0`, an oblivious tensor power
preserves the exact greedy-to-optimal ratio `ρ_0(Q_r) = (r * G_1) / (r * O_1) = G_1 / O_1`. -/
theorem oc02_tensor_ratio_invariant (g1 o1 : ℝ) (r : ℕ) (hr : 1 ≤ r) (ho1 : 0 < o1) :
    tensorRatio g1 o1 r = g1 / o1 := by
  unfold tensorRatio
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have hden_pos : 0 < (r : ℝ) * o1 := mul_pos hr_pos ho1
  apply mul_right_cancel₀ hden_pos.ne'
  rw [div_mul_cancel₀ _ hden_pos.ne']
  calc
    (r : ℝ) * g1 = (r : ℝ) * ((g1 / o1) * o1) := by rw [div_mul_cancel₀ g1 ho1.ne']
    _ = (g1 / o1) * ((r : ℝ) * o1) := by ring

/-- **Theorem 1b (`oc02_tensor_normalized_invariance`)**:
For every copy count `r ≥ 1` and positive base entropy `H_1 > 0`, the entropy-normalized critical
constant is strictly invariant under oblivious `r`-fold tensor powers:
`c_sqrt(Q_r) / √(H_0(Q_r)) = c_1 / √H_1`. -/
theorem oc02_tensor_normalized_invariance (c1 h1 : ℝ) (r : ℕ) (hr : 1 ≤ r) (hh1 : 0 < h1) :
    tensorCSqrt c1 r / Real.sqrt (tensorEntropy h1 r) = c1 / Real.sqrt h1 := by
  unfold tensorCSqrt tensorEntropy
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hsh_pos : 0 < Real.sqrt h1 := Real.sqrt_pos.mpr hh1
  have hden_pos : 0 < Real.sqrt (r : ℝ) * Real.sqrt h1 := mul_pos hsr_pos hsh_pos
  rw [Real.sqrt_mul hr_pos.le]
  apply mul_right_cancel₀ hden_pos.ne'
  rw [div_mul_cancel₀ _ hden_pos.ne']
  calc
    Real.sqrt (r : ℝ) * c1 = Real.sqrt (r : ℝ) * ((c1 / Real.sqrt h1) * Real.sqrt h1) := by
      rw [div_mul_cancel₀ c1 hsh_pos.ne']
    _ = (c1 / Real.sqrt h1) * (Real.sqrt (r : ℝ) * Real.sqrt h1) := by ring

/-- **Theorem 1c (`oc02_tensor_unnormalized_blowup`)**:
Whenever `c_1 > 0`, the unnormalized tensor-power constant `tensorCSqrt c1 r = √r * c_1` exceeds
every finite real bound `B` for a sufficiently large copy count `r ≥ 1`. -/
theorem oc02_tensor_unnormalized_blowup (c1 B : ℝ) (hc1 : 0 < c1) :
    ∃ r : ℕ, 1 ≤ r ∧ B < tensorCSqrt c1 r := by
  rcases exists_nat_gt (max 1 (B / c1)) with ⟨N, hN⟩
  have h1_lt : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left 1 (B / c1)) hN
  have hB_lt : B / c1 < (N : ℝ) := lt_of_le_of_lt (le_max_right 1 (B / c1)) hN
  have hN_ge1 : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    norm_num at h1_lt
  refine ⟨N * N, ?_, ?_⟩
  · calc
      1 = 1 * 1 := rfl
      _ ≤ N * N := Nat.mul_le_mul hN_ge1 hN_ge1
  · unfold tensorCSqrt
    have hcast : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
      rw [Nat.cast_mul, sq]
    rw [hcast, Real.sqrt_sq (Nat.cast_nonneg N)]
    have hmul : B / c1 * c1 < (N : ℝ) * c1 := mul_lt_mul_of_pos_right hB_lt hc1
    rwa [div_mul_cancel₀ B hc1.ne'] at hmul

/-- **Theorem 1d (`oc02_no_unnormalized_universal_constant`)**:
Refutation of an unnormalized universal constant (`M-041`): given any oblivious base witness with
`c_1 > 0`, no finite real constant `C` can bound `tensorCSqrt c1 r` uniformly over all `r ≥ 1`. -/
theorem oc02_no_unnormalized_universal_constant (base : ObliviousBaseInvariants) :
    ¬ ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → tensorCSqrt base.c1 r ≤ C := by
  rintro ⟨C, hC⟩
  rcases oc02_tensor_unnormalized_blowup base.c1 C base.hc1_pos with ⟨r, hr, hlt⟩
  have hle : tensorCSqrt base.c1 r ≤ C := hC r hr
  linarith

end TensorPowerScaling

/-! ## Section 2: Double-Normalized Universal Ceiling & `Θ(√B_log)` Blow-Up (Theorems W3-1a & W3-1b) -/

section DoubleNormalizedCeiling

/-- Dimension-free Wave 3 universal ceiling on the entropy-normalized constant `c_sqrt / √H_0`:
`2 * √(2 * (k_read * B_log + 2))`. -/
noncomputable def doubleNormCeiling (kRead : ℕ) (bLog : ℝ) : ℝ :=
  2 * Real.sqrt (2 * ((kRead : ℝ) * bLog + 2))

/-- **Theorem 2a (`oc02_double_norm_ceiling_pos`)**:
For every `k_read : ℕ` and `B_log ≥ 0`, the universal ceiling is strictly positive. -/
theorem oc02_double_norm_ceiling_pos (kRead : ℕ) (bLog : ℝ) (hb : 0 ≤ bLog) :
    0 < doubleNormCeiling kRead bLog := by
  unfold doubleNormCeiling
  have hinner : 0 < 2 * ((kRead : ℝ) * bLog + 2) := by positivity
  have hsqrt : 0 < Real.sqrt (2 * ((kRead : ℝ) * bLog + 2)) := Real.sqrt_pos.mpr hinner
  linarith

/-- **Theorem 2b (`oc02_double_norm_ceiling_mono`)**:
For fixed `k_read`, `doubleNormCeiling kRead` is monotone non-decreasing in `B_log`. -/
theorem oc02_double_norm_ceiling_mono (kRead : ℕ) (b1 b2 : ℝ) (h12 : b1 ≤ b2) :
    doubleNormCeiling kRead b1 ≤ doubleNormCeiling kRead b2 := by
  unfold doubleNormCeiling
  have hinner : 2 * ((kRead : ℝ) * b1 + 2) ≤ 2 * ((kRead : ℝ) * b2 + 2) := by
    have hk : (0 : ℝ) ≤ (kRead : ℝ) := Nat.cast_nonneg kRead
    nlinarith
  have hsq := Real.sqrt_le_sqrt hinner
  linarith

/-- **Theorem 2c (`oc02_double_norm_ceiling_k3`)**:
Exact `k_read = 3` specialization `doubleNormCeiling 3 bLog = 2 * √(2 * (3 * bLog + 2))`. -/
theorem oc02_double_norm_ceiling_k3 (bLog : ℝ) :
    doubleNormCeiling 3 bLog = 2 * Real.sqrt (2 * (3 * bLog + 2)) := by
  unfold doubleNormCeiling
  norm_num

/-- **Theorem 2d (`oc02_double_norm_bound_from_l2_variance`)**:
Algebraic core of Theorem W3-1a: from the `L^2` log-likelihood variance bounds
`‖ℓ_opt‖_2^2 ≤ (k_read B_log + 2) H_0` and `‖ℓ_gr‖_2^2 ≤ (k_read B_log + 2) H_0`,
contraction `c_sqrt ≤ √2 (ρ_0 ‖ℓ_opt‖_2 + ‖ℓ_gr‖_2)`, and `ρ_0 ∈ [0, 1]`, we obtain BOTH:
1. `c_sqrt / √H_0 ≤ 2 √(2 (k_read B_log + 2)) = doubleNormCeiling kRead bLog`, and
2. the dimension-free, `B_log`-free double-normalized universal ceiling
   `c_sqrt / √(H_0 * (k_read B_log + 2)) ≤ 2 √2`. -/
theorem oc02_double_norm_bound_from_l2_variance
    (kRead : ℕ) (bLog h0 rho0 normOpt normGr cSqrt : ℝ)
    (hb : 0 ≤ bLog) (hh0 : 0 < h0)
    (_hrho0 : 0 ≤ rho0) (hrho1 : rho0 ≤ 1)
    (hopt_nn : 0 ≤ normOpt) (hgr_nn : 0 ≤ normGr)
    (hopt_sq : normOpt ^ 2 ≤ ((kRead : ℝ) * bLog + 2) * h0)
    (hgr_sq : normGr ^ 2 ≤ ((kRead : ℝ) * bLog + 2) * h0)
    (hc_le : cSqrt ≤ Real.sqrt 2 * (rho0 * normOpt + normGr)) :
    cSqrt / Real.sqrt h0 ≤ doubleNormCeiling kRead bLog ∧
    cSqrt / Real.sqrt (h0 * ((kRead : ℝ) * bLog + 2)) ≤ 2 * Real.sqrt 2 := by
  set M : ℝ := (kRead : ℝ) * bLog + 2
  have hM_pos : 0 < M := by positivity
  have hopt_le : normOpt ≤ Real.sqrt (M * h0) := by
    have h1 := Real.sqrt_le_sqrt hopt_sq
    rwa [Real.sqrt_sq hopt_nn] at h1
  have hgr_le : normGr ≤ Real.sqrt (M * h0) := by
    have h1 := Real.sqrt_le_sqrt hgr_sq
    rwa [Real.sqrt_sq hgr_nn] at h1
  have hsum_le : rho0 * normOpt + normGr ≤ 2 * Real.sqrt (M * h0) := by
    have hrho_opt : rho0 * normOpt ≤ normOpt := by nlinarith
    linarith
  have hc_bound : cSqrt ≤ 2 * Real.sqrt 2 * Real.sqrt (M * h0) := by
    have h1 : Real.sqrt 2 * (rho0 * normOpt + normGr) ≤ Real.sqrt 2 * (2 * Real.sqrt (M * h0)) :=
      mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg 2)
    linarith
  constructor
  · have hsqrt_h0_pos : 0 < Real.sqrt h0 := Real.sqrt_pos.mpr hh0
    rw [div_le_iff₀ hsqrt_h0_pos]
    unfold doubleNormCeiling
    change cSqrt ≤ 2 * Real.sqrt (2 * M) * Real.sqrt h0
    have hsplit : Real.sqrt (M * h0) = Real.sqrt M * Real.sqrt h0 := Real.sqrt_mul hM_pos.le h0
    have h2M : Real.sqrt 2 * Real.sqrt M = Real.sqrt (2 * M) :=
      (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) M).symm
    have hrhs :
        2 * Real.sqrt (2 * M) * Real.sqrt h0 = 2 * Real.sqrt 2 * Real.sqrt (M * h0) := by
      rw [hsplit, ← h2M]
      ring
    linarith
  · have hprod_pos : 0 < h0 * M := mul_pos hh0 hM_pos
    have hsqrt_prod_pos : 0 < Real.sqrt (h0 * M) := Real.sqrt_pos.mpr hprod_pos
    change cSqrt / Real.sqrt (h0 * M) ≤ 2 * Real.sqrt 2
    rw [div_le_iff₀ hsqrt_prod_pos]
    rw [mul_comm h0 M]
    exact hc_bound

/-- **Theorem 2e (`oc02_no_blog_free_single_norm_ceiling`)**:
Algebraic core of Theorem W3-1b: if a family of witnesses achieves `c_norm(B_log) ≥ κ * √B_log`
for some `κ > 0` across all sufficiently large `B_log ≥ B_0` (such as the `48`-atom rare-coincidence
saturation family with plateau `κ ≈ 0.35`), then **no** finite `B_log`-independent constant `C` can
bound the single-normalized sensitivity `c_sqrt / √H_0`. -/
theorem oc02_no_blog_free_single_norm_ceiling
    (B0 κ : ℝ) (hκ : 0 < κ) (cNorm : ℝ → ℝ)
    (hfamily : ∀ bLog : ℝ, B0 ≤ bLog → κ * Real.sqrt bLog ≤ cNorm bLog) :
    ¬ ∃ C : ℝ, ∀ bLog : ℝ, B0 ≤ bLog → cNorm bLog ≤ C := by
  rintro ⟨C, hC⟩
  rcases exists_nat_gt (max (max B0 1) (C / κ)) with ⟨N, hN⟩
  have h1_lt : (1 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right B0 1) (le_max_left _ _)) hN
  have hB0_lt : B0 < (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left B0 1) (le_max_left _ _)) hN
  have hC_lt : C / κ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hB0_le : B0 ≤ (N : ℝ) ^ 2 := le_trans hB0_lt.le hN_le_sq
  have hlo : κ * Real.sqrt ((N : ℝ) ^ 2) ≤ cNorm ((N : ℝ) ^ 2) := hfamily ((N : ℝ) ^ 2) hB0_le
  have hhi : cNorm ((N : ℝ) ^ 2) ≤ C := hC ((N : ℝ) ^ 2) hB0_le
  rw [Real.sqrt_sq (Nat.cast_nonneg N)] at hlo
  have hmul : κ * (C / κ) < κ * (N : ℝ) := mul_lt_mul_of_pos_left hC_lt hκ
  rw [mul_div_cancel₀ C hκ.ne'] at hmul
  linarith

end DoubleNormalizedCeiling

/-! ## Section 3: Exact Polynomial Carathéodory Support Bound at `k_read = 3` (Theorem W2-2) -/

section CaratheodorySupportBound

/-- Carathéodory support ceiling for the greedy root column `i_1` at `k_read = 3`: `d_root(m) = m + 1`. -/
def caraRoot (m : ℕ) : ℕ := m + 1

/-- Carathéodory support ceiling for the optimal root column `i_opt ≠ i_1` at `k_read = 3`:
`d_opt(m) = 3 m + 4`. -/
def caraOpt (m : ℕ) : ℕ := 3 * m + 4

/-- Carathéodory support ceiling for the remaining two columns `{j_1, j_2}` at `k_read = 3`:
`(m - 1) + 2 + d_root(m) + d_opt(m) + 2 * d_root(m) * d_opt(m)`. -/
def caraRem (m : ℕ) : ℕ :=
  (m - 1) + 2 + caraRoot m + caraOpt m + 2 * caraRoot m * caraOpt m

/-- **Theorem 3a (`oc02_k3_caratheodory_poly_identity`)**:
For every target alphabet size `m ≥ 1`, the remaining-column Carathéodory support bound simplifies
identically to the explicit quadratic polynomial `6 m² + 19 m + 14`. -/
theorem oc02_k3_caratheodory_poly_identity (m : ℕ) (hm : 1 ≤ m) :
    caraRem m = 6 * m ^ 2 + 19 * m + 14 := by
  unfold caraRem caraRoot caraOpt
  have hsub : m - 1 + 2 = m + 1 := by omega
  rw [hsub]
  ring

/-- **Theorem 3b (`oc02_k3_caratheodory_sample_values`)**:
Exact verified sample values of the `k_read = 3` Carathéodory polynomial ceiling at
`m ∈ {2, 3, 4, 8, 16}` matching `gut06_w3_normalized_oc02_cert.json` Check 4. -/
theorem oc02_k3_caratheodory_sample_values :
    caraRem 2 = 76 ∧
    caraRem 3 = 125 ∧
    caraRem 4 = 186 ∧
    caraRem 8 = 550 ∧
    caraRem 16 = 1854 := by
  unfold caraRem caraRoot caraOpt
  norm_num

end CaratheodorySupportBound

/-! ## Section 4: Critical Exponent Separation `δ^(1/2) < δ^(1/4)` on `(0, 1)` (Theorem W3-2) -/

section CriticalExponentSeparation

/-- Fourth root `δ^(1/4)` represented via nested square roots `√(√δ)` (zero `rpow` dependency). -/
noncomputable def quarterRoot (δ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt δ)

/-- Exact square identity `(quarterRoot δ)^2 = √δ` for `δ ≥ 0`. -/
lemma quarterRoot_sq (δ : ℝ) (_hδ : 0 ≤ δ) :
    (quarterRoot δ) ^ 2 = Real.sqrt δ := by
  unfold quarterRoot
  exact Real.sq_sqrt (Real.sqrt_nonneg δ)

/-- Strict positivity `0 < quarterRoot δ` for `0 < δ`. -/
lemma quarterRoot_pos (δ : ℝ) (hδ : 0 < δ) :
    0 < quarterRoot δ := by
  unfold quarterRoot
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hδ)

/-- Strict unit bound `quarterRoot δ < 1` for `0 < δ < 1`. -/
lemma quarterRoot_lt_one (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    quarterRoot δ < 1 := by
  by_contra hge
  have h1 : 1 ≤ quarterRoot δ := not_lt.mp hge
  have hsq1 : 1 ≤ (quarterRoot δ) ^ 2 := by nlinarith
  rw [quarterRoot_sq δ hδ0.le] at hsq1
  have hsq2 : 1 ≤ (Real.sqrt δ) ^ 2 := by nlinarith
  rw [Real.sq_sqrt hδ0.le] at hsq2
  linarith

/-- **Theorem 4a (`oc02_sqrt_lt_quarterRoot`)**:
On the entire open interval `δ ∈ (0, 1)`, the `√δ` scaling strictly lies below the `δ^(1/4)`
Step-2 cascade scaling: `√δ < √(√δ)`. -/
theorem oc02_sqrt_lt_quarterRoot (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.sqrt δ < quarterRoot δ := by
  have hq_pos : 0 < quarterRoot δ := quarterRoot_pos δ hδ0
  have hq_lt1 : quarterRoot δ < 1 := quarterRoot_lt_one δ hδ0 hδ1
  have hsq : (quarterRoot δ) ^ 2 = Real.sqrt δ := quarterRoot_sq δ hδ0.le
  nlinarith

/-- **Theorem 4b (`oc02_quarter_over_half_ratio`)**:
Exact divergence ratio `quarterRoot δ / √δ = 1 / quarterRoot δ` for every `δ > 0`, exceeding `1`
on `(0, 1)`. -/
theorem oc02_quarter_over_half_ratio (δ : ℝ) (hδ0 : 0 < δ) :
    quarterRoot δ / Real.sqrt δ = 1 / quarterRoot δ := by
  have hq_pos : 0 < quarterRoot δ := quarterRoot_pos δ hδ0
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsq : (quarterRoot δ) ^ 2 = Real.sqrt δ := quarterRoot_sq δ hδ0.le
  apply mul_right_cancel₀ hsqrt_pos.ne'
  rw [div_mul_cancel₀ _ hsqrt_pos.ne']
  calc
    quarterRoot δ = 1 * quarterRoot δ := by ring
    _ = ((1 / quarterRoot δ) * quarterRoot δ) * quarterRoot δ := by
          rw [div_mul_cancel₀ 1 hq_pos.ne']
    _ = (1 / quarterRoot δ) * (quarterRoot δ) ^ 2 := by ring
    _ = (1 / quarterRoot δ) * Real.sqrt δ := by rw [hsq]

/-- **Theorem 4c (`oc02_quarter_dominates_half_unboundedly`)**:
Unbounded dominance as `δ ↓ 0`: for every finite factor `M > 0`, there exists `δ ∈ (0, 1)` such
that `M * √δ < δ^(1/4)` (proving that any blocked-retie `Θ(δ^(1/4))` Step-2 cascade strictly
violates every `O(√δ)` envelope as `δ ↓ 0`). -/
theorem oc02_quarter_dominates_half_unboundedly (M : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ M * Real.sqrt δ < quarterRoot δ := by
  set q : ℝ := 1 / (M + 2)
  have hden_pos : 0 < M + 2 := by linarith
  have hq_pos : 0 < q := div_pos one_pos hden_pos
  have hq_lt1 : q < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have hMq_lt1 : M * q < 1 := by
    have h1 : M * q = M / (M + 2) := by
      dsimp only [q]
      ring
    rw [h1, div_lt_one hden_pos]
    linarith
  refine ⟨q ^ 4, by positivity, ?_, ?_⟩
  · have hq2_lt1 : q ^ 2 < 1 := by nlinarith
    have hq2_pos : 0 < q ^ 2 := by positivity
    have hq4_eq : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    rw [hq4_eq]
    nlinarith
  · have hq4_eq : q ^ 4 = (q ^ 2) ^ 2 := by ring
    have hsqrt_q4 : Real.sqrt (q ^ 4) = q ^ 2 := by
      rw [hq4_eq]
      exact Real.sqrt_sq (sq_nonneg q)
    have hqroot : quarterRoot (q ^ 4) = q := by
      unfold quarterRoot
      rw [hsqrt_q4]
      exact Real.sqrt_sq hq_pos.le
    rw [hsqrt_q4, hqroot]
    have hmul : (M * q) * q < 1 * q := mul_lt_mul_of_pos_right hMq_lt1 hq_pos
    linarith [show M * q ^ 2 = (M * q) * q by ring]

end CriticalExponentSeparation

end EMFFUnified.OC02Scaling
