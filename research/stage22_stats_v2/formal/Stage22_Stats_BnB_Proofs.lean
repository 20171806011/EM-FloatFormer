import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# EM-FloatFormer Stage 22 Wave-2 Statistics & Parity Formalization (`Stage22_Stats_BnB`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization of the certified Branch-and-Bound supremum enclosure, Clopper-Pearson
zero-event bounds, Track 1A Stack v2 per-flow norm cap, dual `T_ORACLE` floor
equivalence, and `rsLoRA 4 / sqrt(r)` normalization.

Targets `-DwarningAsError=true` and strict 1:1 transitive kernel audit against
`{propext, Classical.choice, Quot.sound}` on GitHub Actions Cloud CI, with zero
`sorry`, `admit`, `axiom`, `native_decide`, or `bv_decide`.

## Public Theorems

1. `trinomial_monotone_interval_enclosure`:
   Monotone-factor interval enclosure for paired binary trinomial terms
   `(u + d)^k10 * u^k01 * (1 - 2*u - d)^ktie` over `[a, b]` (including negative
   non-inferiority margins `d < 0` when `0 ≤ a + d` and `0 ≤ 1 - 2*b - d`).
2. `bnb_partition_supremum_sound`:
   Soundness of adaptive branch-and-bound splitting across `[a, m]` and `[m, b]`.
3. `clopper_pearson_zero_event_tail_bound`:
   Exact zero-event one-sided Clopper-Pearson lower tail implication:
   `(1 - p)^n ≤ alpha` implies `1 - alpha^(1 / n) ≤ p`.
4. `clopper_pearson_zero_event_monotone_in_n`:
   Monotonicity of `(1 - p)^n` in independent root sample size `n` for `p ∈ [0, 1]`.
5. `per_flow_cap_norm_bound`:
   Nonnegativity and `K * tau` aggregate upper bound under per-flow capping `min (g i) tau`,
   holding even if an individual flow norm diverges.
6. `per_flow_cap_preserves_converged_flow`:
   Downward-only cap `min g tau = g` for every converged flow `0 ≤ g ≤ tau`.
7. `dual_t_oracle_effective_floor`:
   Exact integer equivalence of the Dot #58/#59 dual `T_ORACLE` gate:
   `h0 ≥ 58 ∧ h5 ≥ 58 ∧ h10 - h0 ≤ 3 ∧ h10 - h5 ≤ 3 ↔ h0 ≥ max 58 (h10 - 3) ∧ h5 ≥ max 58 (h10 - 3)`.
8. `rslora_scaling_monotonicity_and_r16`:
   Exact `rsLoRA` normalization `4 / Real.sqrt 16 = 1` and antotonicity in rank `r > 0`.
-/

namespace Stage22_Stats_BnB

open scoped BigOperators

/-! ## Private Elementary Helpers -/

private lemma pos_rpow_nat (x : ℝ) (hx : 0 < x) : ∀ n : ℕ, x ^ (n : ℝ) = x ^ n
  | 0 => by rw [Nat.cast_zero, Real.rpow_zero, pow_zero]
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_add hx, Real.rpow_one,
        pos_rpow_nat x hx n, pow_succ]

private lemma pos_pow_lt_pow {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∀ n : ℕ, 1 ≤ n → x ^ n < y ^ n
  | 0, hn => by omega
  | 1, _ => by
      rw [pow_one, pow_one]
      exact hxy
  | n + 2, _ => by
      have ih : x ^ (n + 1) < y ^ (n + 1) := pos_pow_lt_pow hx hxy (n + 1) (by omega)
      have hy : 0 < y := lt_trans hx hxy
      calc x ^ (n + 2)
          = x ^ (n + 1) * x := pow_succ x (n + 1)
        _ < y ^ (n + 1) * x := mul_lt_mul_of_pos_right ih hx
        _ < y ^ (n + 1) * y := mul_lt_mul_of_pos_left hxy (pow_pos hy (n + 1))
        _ = y ^ (n + 2) := (pow_succ y (n + 1)).symm

/-! ## Section 1: Certified Branch-and-Bound Trinomial Supremum -/

/-- **Theorem 1 (`trinomial_monotone_interval_enclosure`)**:
For any sub-interval `[a, b]` inside the feasible paired-binary nuisance domain
(`0 ≤ a`, `0 ≤ a + d`, `0 ≤ 1 - 2*b - d`) and any counts `k10 k01 ktie : ℕ`,
every trinomial probability factor at `u ∈ [a, b]` is dominated by the endpoint
monotone-factor enclosure `(b + d)^k10 * b^k01 * (1 - 2*a - d)^ktie`. -/
theorem trinomial_monotone_interval_enclosure
    (a u b d : ℝ) (k10 k01 ktie : ℕ)
    (ha : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b)
    (had : 0 ≤ a + d) (hrem : 0 ≤ 1 - 2 * b - d) :
    (u + d) ^ k10 * u ^ k01 * (1 - 2 * u - d) ^ ktie ≤
      (b + d) ^ k10 * b ^ k01 * (1 - 2 * a - d) ^ ktie := by
  have hu : 0 ≤ u := le_trans ha hau
  have hud : 0 ≤ u + d := by linarith
  have h12u : 0 ≤ 1 - 2 * u - d := by linarith
  have h1 : (u + d) ^ k10 ≤ (b + d) ^ k10 :=
    pow_le_pow_left₀ hud (by linarith) k10
  have h2 : u ^ k01 ≤ b ^ k01 :=
    pow_le_pow_left₀ hu hub k01
  have h3 : (1 - 2 * u - d) ^ ktie ≤ (1 - 2 * a - d) ^ ktie :=
    pow_le_pow_left₀ h12u (by linarith) ktie
  have h12 : (u + d) ^ k10 * u ^ k01 ≤ (b + d) ^ k10 * b ^ k01 :=
    mul_le_mul h1 h2 (pow_nonneg hu k01) (pow_nonneg (by linarith) k10)
  exact mul_le_mul h12 h3 (pow_nonneg h12u ktie)
    (mul_nonneg (pow_nonneg (by linarith) k10) (pow_nonneg (by linarith) k01))

/-- **Theorem 2 (`bnb_partition_supremum_sound`)**:
If `f : ℝ → ℝ` is bounded above by `U1` on `[a, m]` and by `U2` on `[m, b]`,
then `f u ≤ max U1 U2` for every `u ∈ [a, b]`. -/
theorem bnb_partition_supremum_sound
    (f : ℝ → ℝ) (a m b U1 U2 : ℝ)
    (h1 : ∀ x : ℝ, a ≤ x → x ≤ m → f x ≤ U1)
    (h2 : ∀ x : ℝ, m ≤ x → x ≤ b → f x ≤ U2) :
    ∀ u : ℝ, a ≤ u → u ≤ b → f u ≤ max U1 U2 := by
  intro u hau hub
  rcases le_total u m with hum | hmu
  · exact le_trans (h1 u hau hum) (le_max_left U1 U2)
  · exact le_trans (h2 u hmu hub) (le_max_right U1 U2)

/-! ## Section 2: Clopper-Pearson Zero-Event Bounds -/

/-- **Theorem 3 (`clopper_pearson_zero_event_tail_bound`)**:
For sample size `n ≥ 1`, level `alpha ∈ (0, 1)`, and event probability `p ∈ [0, 1]`,
if `(1 - p)^n ≤ alpha` then `1 - alpha^(1 / n) ≤ p`. -/
theorem clopper_pearson_zero_event_tail_bound
    (n : ℕ) (p alpha : ℝ)
    (hn : 1 ≤ n) (hα_pos : 0 < alpha) (_hα_lt1 : alpha < 1)
    (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (htail : (1 - p) ^ n ≤ alpha) :
    1 - alpha ^ (1 / (n : ℝ)) ≤ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < alpha ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hα_pos (1 / (n : ℝ))
  have hmul : 1 / (n : ℝ) * (n : ℝ) = 1 := by
    rw [one_div, inv_mul_cancel₀ hn_pos.ne']
  have hpow_alpha : (alpha ^ (1 / (n : ℝ))) ^ n = alpha := by
    rw [← pos_rpow_nat _ hr_pos n, ← Real.rpow_mul hα_pos.le, hmul, Real.rpow_one]
  by_contra hnot
  have hlt : alpha ^ (1 / (n : ℝ)) < 1 - p := by linarith
  have hpow_lt : (alpha ^ (1 / (n : ℝ))) ^ n < (1 - p) ^ n :=
    pos_pow_lt_pow hr_pos hlt n hn
  linarith

/-- **Theorem 4 (`clopper_pearson_zero_event_monotone_in_n`)**:
For `p ∈ [0, 1]` and `m ≤ n`, the zero-event survival probability is antitone in `n`:
`(1 - p)^n ≤ (1 - p)^m`. -/
theorem clopper_pearson_zero_event_monotone_in_n
    (p : ℝ) (m n : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmn : m ≤ n) :
    (1 - p) ^ n ≤ (1 - p) ^ m := by
  have haux : ∀ d : ℕ, (1 - p) ^ (m + d) ≤ (1 - p) ^ m := by
    intro d
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
        have h1p_nn : 0 ≤ 1 - p := by linarith
        have h1p_le1 : 1 - p ≤ 1 := by linarith
        have hstep : (1 - p) ^ (m + d + 1) ≤ (1 - p) ^ (m + d) := by
          calc (1 - p) ^ (m + d + 1)
              = (1 - p) ^ (m + d) * (1 - p) := pow_succ (1 - p) (m + d)
            _ ≤ (1 - p) ^ (m + d) * 1 :=
                mul_le_mul_of_nonneg_left h1p_le1 (pow_nonneg h1p_nn (m + d))
            _ = (1 - p) ^ (m + d) := mul_one _
        have hrew : m + (d + 1) = m + d + 1 := by omega
        rw [hrew]
        exact le_trans hstep ih
  have hmn_eq : n = m + (n - m) := by omega
  rw [hmn_eq]
  exact haux (n - m)

/-! ## Section 3: Track 1A Stack v2 Per-Flow Norm Cap & `rsLoRA` -/

/-- **Theorem 5 (`per_flow_cap_norm_bound`)**:
For any cap `tau > 0` and any `K` nonnegative flow norms `g : Fin K → ℝ`,
the capped sum satisfies `0 ≤ ∑ i, min (g i) tau ≤ K * tau`, isolating arbitrary
single-flow divergence (e.g., `tau_flow = 0.50` in Track 1A Stack v2). -/
theorem per_flow_cap_norm_bound
    (K : ℕ) (tau : ℝ) (g : Fin K → ℝ)
    (htau : 0 < tau) (hg : ∀ i : Fin K, 0 ≤ g i) :
    0 ≤ ∑ i : Fin K, min (g i) tau ∧
      (∑ i : Fin K, min (g i) tau) ≤ (K : ℝ) * tau := by
  refine ⟨?_, ?_⟩
  · have hzero : (∑ _ : Fin K, (0 : ℝ)) = 0 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_zero]
    rw [← hzero]
    exact Finset.sum_le_sum fun i _ => le_min (hg i) (le_of_lt htau)
  · calc (∑ i : Fin K, min (g i) tau)
        ≤ ∑ _ : Fin K, tau := Finset.sum_le_sum fun i _ => min_le_right (g i) tau
      _ = (K : ℝ) * tau := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 6 (`per_flow_cap_preserves_converged_flow`)**:
For any converged flow norm `0 ≤ g ≤ tau`, the downward-only cap is the identity:
`min g tau = g`. -/
theorem per_flow_cap_preserves_converged_flow
    (g tau : ℝ) (_hg0 : 0 ≤ g) (hgt : g ≤ tau) :
    min g tau = g :=
  min_eq_left hgt

/-- **Theorem 7 (`dual_t_oracle_effective_floor`)**:
Exact integer equivalence of the Dot #58/#59 dual `T_ORACLE` retention gate:
`h0 ≥ 58 ∧ h5 ≥ 58 ∧ h10 - h0 ≤ 3 ∧ h10 - h5 ≤ 3 ↔ h0 ≥ max 58 (h10 - 3) ∧ h5 ≥ max 58 (h10 - 3)`. -/
theorem dual_t_oracle_effective_floor (h0 h5 h10 : ℤ) :
    (h0 ≥ 58 ∧ h5 ≥ 58 ∧ h10 - h0 ≤ 3 ∧ h10 - h5 ≤ 3) ↔
      (h0 ≥ max 58 (h10 - 3) ∧ h5 ≥ max 58 (h10 - 3)) := by
  constructor
  · rintro ⟨hh0, hh5, hd0, hd5⟩
    exact ⟨max_le hh0 (by omega), max_le hh5 (by omega)⟩
  · rintro ⟨hm0, hm5⟩
    have h0_58 : h0 ≥ 58 := le_trans (le_max_left 58 (h10 - 3)) hm0
    have h5_58 : h5 ≥ 58 := le_trans (le_max_left 58 (h10 - 3)) hm5
    have h0_rel : h0 ≥ h10 - 3 := le_trans (le_max_right 58 (h10 - 3)) hm0
    have h5_rel : h5 ≥ h10 - 3 := le_trans (le_max_right 58 (h10 - 3)) hm5
    exact ⟨h0_58, h5_58, by omega, by omega⟩

/-- **Theorem 8 (`rslora_scaling_monotonicity_and_r16`)**:
Fixed `rsLoRA` scaling `4 / sqrt(r)` evaluates to `1` at `r = 16` and is antitone
on `(0, ∞)`. -/
theorem rslora_scaling_monotonicity_and_r16 :
    4 / Real.sqrt 16 = 1 ∧
      ∀ r1 r2 : ℝ, 0 < r1 → r1 ≤ r2 → 4 / Real.sqrt r2 ≤ 4 / Real.sqrt r1 := by
  refine ⟨?_, ?_⟩
  · have h16 : Real.sqrt 16 = 4 := by
      have h : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h16]
    norm_num
  · intro r1 r2 hr1 hle
    have hs1 : 0 < Real.sqrt r1 := Real.sqrt_pos.mpr hr1
    have hs2 : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr (lt_of_lt_of_le hr1 hle)
    have hsqrt_le : Real.sqrt r1 ≤ Real.sqrt r2 := Real.sqrt_le_sqrt hle
    rw [div_le_div_iff₀ hs2 hs1]
    linarith

end Stage22_Stats_BnB

/-! ## Strict 1:1 Transitive Kernel Axiom Audit -/

#print axioms Stage22_Stats_BnB.trinomial_monotone_interval_enclosure
#print axioms Stage22_Stats_BnB.bnb_partition_supremum_sound
#print axioms Stage22_Stats_BnB.clopper_pearson_zero_event_tail_bound
#print axioms Stage22_Stats_BnB.clopper_pearson_zero_event_monotone_in_n
#print axioms Stage22_Stats_BnB.per_flow_cap_norm_bound
#print axioms Stage22_Stats_BnB.per_flow_cap_preserves_converged_flow
#print axioms Stage22_Stats_BnB.dual_t_oracle_effective_floor
#print axioms Stage22_Stats_BnB.rslora_scaling_monotonicity_and_r16
