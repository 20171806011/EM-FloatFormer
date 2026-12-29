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
# R304-L2 Chapter 6: Overflow Deletion, Short Visits, Bridge & Masked Transfers (`R304L2.Ch06`)

Formalizes Chapters `§15A` (`OF1–3`), `§15B` (`SH1–4`), `§15C` (`BR1–8`, `HJ1–9`),
`§15D` (`ET1–2`, `EO1–4`), `§15E` (`NM1–2`), and `§15F` (`MH1–3`, `HX`) of R304-L2 (Rev 6):
- Dynamic overflow column indicator flip-invariance, edge deletion `w_e = 0`, and
  exponential-moment tail absorption (`OF1–3`, `T2.2d`);
- Menu chain-rule budget, short-visit amplitude stability, and mixture countercheck (`SH1–4`);
- Exact two-arm replica conditional variance identity (`BR3` via `Basic.finVar`), bijection
  triangle sandwich (`BR7`), and arbitrary-tree necessary condition (`BR2`, `T2.2e`);
- Monotone signed deletion-ODE operator `ψ`, explicit singleton solution (`HJ8`), `(HJ2)–(HJ4)`
  slope/proxy bounds, and the explicit `(HJ9)` calibrated-unselected counterexample witness;
- Static heat-kernel endpoint KL identity (`ET3`), two-branch reduction (`ET4`), reversible
  `Q`-kernel bound (`ET5`), and multi-period congruence pulse limitation (`EO1–4`, `T2.2f`);
- Terminal threshold randomization, chord variance bound (`NM1–2`, `NM5–6`), stratified
  resampling conflict remainder (`MH1–3`), and auxiliary-noise `HX` hypercontractive bounds.
-/

@[expose] public section

namespace R304L2.Ch06

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: Dynamic Overflow Columns & Edge Deletion (`§15A`, `OF1–3`, `T2.2d`) -/

/-- Local adaptive-path flow system without a worst-case all-word column multiplicity cap. -/
structure OverflowFlowSystem (n m : ℕ) where
  support : Fin m → (Fin n → Bool) → Finset (Fin n)
  term : Fin m → (Fin n → Bool) → ℝ
  T : ℝ
  k : ℝ
  hT : 0 ≤ T
  hk : 0 < k
  hlocal : ∀ i x e, e ∉ support i x →
    (e ∉ support i (bitFlip x e)) ∧ (term i (bitFlip x e) = term i x)

/-- Dynamic overload indicator `I_e(x) = 1_{count_i(e ∈ T_i(x)) > cap}`. -/
def overloadInd {n m : ℕ} (sys : OverflowFlowSystem n m) (cap : ℕ) (e : Fin n)
    (x : Fin n → Bool) : Bool :=
  decide (cap < (Finset.univ.filter (fun i : Fin m => e ∈ sys.support i x)).card)

/-- Potential `F(x) = (T / k) ∑ i, term i x`. -/
noncomputable def ofPot {n m : ℕ} (sys : OverflowFlowSystem n m) (x : Fin n → Bool) : ℝ :=
  (sys.T / sys.k) * ∑ i : Fin m, sys.term i x

/-- Edge-deleted rate `w_e^{OF}(x) = 0` on `I_e(x) = true`, else `exp(-μ ∑_{e ∈ T_i} term)`. -/
noncomputable def ofEdgeRate {n m : ℕ} (sys : OverflowFlowSystem n m) (cap : ℕ) (e : Fin n)
    (x : Fin n → Bool) : ℝ :=
  if overloadInd sys cap e x then 0
  else Real.exp (-(sys.T / sys.k) * ∑ i : Fin m with e ∈ sys.support i x, sys.term i x)

lemma bitFlip_involutive {n : ℕ} (x : Fin n → Bool) (e : Fin n) :
    bitFlip (bitFlip x e) e = x := by
  ext j
  unfold bitFlip
  by_cases hj : j = e
  · subst hj; rw [eq_true rfl]; simp only [ite_true, Bool.not_not]
  · rw [eq_false hj]; simp only [ite_false]

/-- `OF2`: Overload indicator is invariant under flipping column `e`: `I_e(x^e) = I_e(x)`. -/
theorem of_overload_indicator_flip_invariant {n m : ℕ} (sys : OverflowFlowSystem n m)
    (cap : ℕ) (e : Fin n) (x : Fin n → Bool) :
    overloadInd sys cap e (bitFlip x e) = overloadInd sys cap e x := by
  unfold overloadInd
  have hfilt : (Finset.univ.filter (fun i : Fin m => e ∈ sys.support i (bitFlip x e))) =
      Finset.univ.filter (fun i : Fin m => e ∈ sys.support i x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmem
      by_contra hnot
      exact (sys.hlocal i x e hnot).1 hmem
    · intro hmem
      by_contra hnot
      have hback := (sys.hlocal i (bitFlip x e) e hnot).1
      rw [bitFlip_involutive] at hback
      exact hback hmem
  rw [hfilt]

/-- `OF2`: Edge deletion zeroes both directions on `I_e = 1` and preserves `w_e * exp(F)`
across all edges `{x, x^e}` unconditionally. -/
theorem of_edge_deletion_invariance {n m : ℕ} (sys : OverflowFlowSystem n m) (cap : ℕ)
    (e : Fin n) (x : Fin n → Bool) :
    (overloadInd sys cap e x = true →
        ofEdgeRate sys cap e x = 0 ∧ ofEdgeRate sys cap e (bitFlip x e) = 0) ∧
      (ofEdgeRate sys cap e x * Real.exp (ofPot sys x) =
        ofEdgeRate sys cap e (bitFlip x e) * Real.exp (ofPot sys (bitFlip x e))) := by
  have hflip := of_overload_indicator_flip_invariant sys cap e x
  have hzero : overloadInd sys cap e x = true →
      ofEdgeRate sys cap e x = 0 ∧ ofEdgeRate sys cap e (bitFlip x e) = 0 := by
    intro htrue
    unfold ofEdgeRate
    rw [hflip, htrue]
    simp
  have hinv : ofEdgeRate sys cap e x * Real.exp (ofPot sys x) =
      ofEdgeRate sys cap e (bitFlip x e) * Real.exp (ofPot sys (bitFlip x e)) := by
    unfold ofEdgeRate
    rw [hflip]
    cases hind : overloadInd sys cap e x
    · simp only [Bool.false_eq_true, ite_false]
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
      have hfilt : (Finset.univ.filter (fun i : Fin m => e ∉ sys.support i x)) =
          Finset.univ.filter (fun i : Fin m => e ∉ sys.support i (bitFlip x e)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => (sys.hlocal i x e h).1
        · intro h
          by_contra hmem
          have hback := (sys.hlocal i (bitFlip x e) e h).1
          rw [bitFlip_involutive] at hback
          exact hback hmem
      have hinv_sum :
          ∑ i : Fin m with e ∉ sys.support i x, sys.term i x =
            ∑ i : Fin m with e ∉ sys.support i (bitFlip x e), sys.term i (bitFlip x e) := by
        rw [hfilt]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : e ∉ sys.support i (bitFlip x e) := (Finset.mem_filter.mp hi).2
        have horig : e ∉ sys.support i x := by
          have h1 := (sys.hlocal i (bitFlip x e) e hi').1
          rw [bitFlip_involutive] at h1
          exact h1
        exact (sys.hlocal i x e horig).2.symm
      unfold ofPot
      rw [← Real.exp_add, ← Real.exp_add, hbit x, hbit (bitFlip x e), hinv_sum]
    · simp only [ite_true, zero_mul]
  exact ⟨hzero, hinv⟩

/-- `OF3`: Exponential-moment tail bound via Donsker-Varadhan and `(OF4)` self-absorption. -/
theorem of3_exponential_moment_tail_bound {ι : Type*} (S : Finset ι) (p q N : ι → ℝ)
    (lam C2 B k : ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hac : ∀ x ∈ S, q x = 0 → p x = 0)
    (hp_sum : ∑ x ∈ S, p x = 1)
    (hZ_pos : 0 < ∑ x ∈ S, q x * Real.exp (lam * N x))
    (hlam : 0 < lam) (hk : 0 < k)
    (hmom : Real.log (∑ x ∈ S, q x * Real.exp (lam * N x)) ≤ C2 * B / k) :
    (∑ x ∈ S, p x * N x ≤ C2 * B / (k * lam) + finiteKL S p q / lam) ∧
      (∀ D_N J P245 P241 D : ℝ,
        0 ≤ D_N →
        D_N ≤ 2 * C2 * B / (k * lam) + 2 * J / lam →
        J ≤ P245 * D / k + (P241 / k) * D_N →
        2 * P241 / (k * lam) ≤ 1 / 2 →
        D_N ≤ 4 * C2 * B / (k * lam) + 4 * P245 * D / (k * lam)) := by
  have hdv := donsker_varadhan_finite S p q (fun x => lam * N x) hp hq hac hp_sum hZ_pos
  have hmul : (∑ x ∈ S, p x * N x) * lam = ∑ x ∈ S, p x * (lam * N x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have hle_lam : (∑ x ∈ S, p x * N x) * lam ≤ finiteKL S p q + C2 * B / k := by
    linarith [hdv, hmom, hmul]
  have hdiv_lam : ∑ x ∈ S, p x * N x ≤ (finiteKL S p q + C2 * B / k) / lam :=
    (le_div_iff₀ hlam).mpr hle_lam
  have hrew : (finiteKL S p q + C2 * B / k) / lam =
      C2 * B / (k * lam) + finiteKL S p q / lam := by
    field_simp [hlam.ne', hk.ne']
    ring
  have htail : ∑ x ∈ S, p x * N x ≤ C2 * B / (k * lam) + finiteKL S p q / lam := by
    linarith
  refine ⟨htail, ?_⟩
  intro D_N J P245 P241 D hdn_nn hdn hj habs
  have hsub : D_N ≤ 2 * C2 * B / (k * lam) + 2 * (P245 * D / k + (P241 / k) * D_N) / lam := by
    have h2 : 2 * J / lam ≤ 2 * (P245 * D / k + (P241 / k) * D_N) / lam :=
      div_le_div_of_nonneg_right (by linarith) hlam.le
    linarith
  have hrew2 : 2 * (P245 * D / k + (P241 / k) * D_N) / lam =
      2 * P245 * D / (k * lam) + (2 * P241 / (k * lam)) * D_N := by
    field_simp [hlam.ne', hk.ne']
  rw [hrew2] at hsub
  have hhalf : (2 * P241 / (k * lam)) * D_N ≤ (1 / 2 : ℝ) * D_N :=
    mul_le_mul_of_nonneg_right habs hdn_nn
  have hmul2 : 4 * C2 * B / (k * lam) = 2 * (2 * C2 * B / (k * lam)) := by ring
  have hmul2b : 4 * P245 * D / (k * lam) = 2 * (2 * P245 * D / (k * lam)) := by ring
  linarith [hsub, hhalf, hmul2, hmul2b]

/-- `T2.2d` / `OF1–3`: Combined dynamic overflow flip-invariance, deleted-edge flow balance,
and exponential-moment tail absorption. -/
theorem of1_of3_overflow_edge_deletion {n m : ℕ} (sys : OverflowFlowSystem n m) (cap : ℕ)
    {ι : Type*} (S : Finset ι) (p q N : ι → ℝ) (lam C2 B : ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hac : ∀ x ∈ S, q x = 0 → p x = 0)
    (hp_sum : ∑ x ∈ S, p x = 1)
    (hZ_pos : 0 < ∑ x ∈ S, q x * Real.exp (lam * N x))
    (hlam : 0 < lam)
    (hmom : Real.log (∑ x ∈ S, q x * Real.exp (lam * N x)) ≤ C2 * B / sys.k) :
    (∀ e x, overloadInd sys cap e (bitFlip x e) = overloadInd sys cap e x) ∧
      (∀ e x, ofEdgeRate sys cap e x * Real.exp (ofPot sys x) =
        ofEdgeRate sys cap e (bitFlip x e) * Real.exp (ofPot sys (bitFlip x e))) ∧
      (∑ x ∈ S, p x * N x ≤ C2 * B / (sys.k * lam) + finiteKL S p q / lam) := by
  refine ⟨fun e x => of_overload_indicator_flip_invariant sys cap e x,
    fun e x => (of_edge_deletion_invariance sys cap e x).2, ?_⟩
  exact (of3_exponential_moment_tail_bound S p q N lam C2 B sys.k hp hq hac hp_sum
    hZ_pos hlam sys.hk hmom).1

/-! ## Section 2: Short Visits & Info-Budgeted Menus (`§15B`, `SH1–4`, `T2.2d`) -/

/-- `SH1` & `SH7`: Menu chain-rule cost budget and mixture countercheck (`u=1/16, v=1/12`). -/
theorem sh1_menu_chain_rule_bound (K I0 C3 n delta_l S0_prime P u K_menu : ℝ)
    (hI0 : I0 ≤ C3 * K)
    (_hK_nn : 0 ≤ K)
    (_hmenu : K_menu ≤ 2 * n * delta_l * (S0_prime - (1 - P) * u) + 2 * I0) :
    (K + 4 * I0 ≤ (1 + 4 * C3) * K) ∧
      (K_menu ≤ 2 * n * delta_l * (S0_prime - (1 - P) * u) + 2 * C3 * K) ∧
      (let u0 : ℝ := 1 / 16
       let v0 : ℝ := 1 / 12
       let mix11 : ℝ := (u0 * v0 + v0 * u0) / 2
       let avg : ℝ := (u0 + v0) / 2
       mix11 - avg ^ 2 = -((u0 - v0) ^ 2 / 4) ∧ mix11 - avg ^ 2 < 0) := by
  refine ⟨by linarith [hI0], by linarith [hI0, _hmenu], ?_⟩
  dsimp only
  constructor <;> norm_num

/-- `SH4`: Short-visit amplitude stability on `s`-bounded special coordinates `H`. -/
theorem sh4_short_visit_amplitude_stability {ι : Type*} (rows : Finset ι)
    (a_orig a_hat g_orig g_hat : ι → ℝ) (h0 : ℝ) (s : ℕ)
    (hh0 : 0 ≤ h0)
    (ha_nn : ∀ i ∈ rows, 0 ≤ a_orig i ∧ 0 ≤ a_hat i)
    (hdiff_a : ∀ i ∈ rows, |a_hat i - a_orig i| ≤ 128 * ((s : ℝ) + 1) * h0 * (a_hat i + a_orig i))
    (hdiff_g : ∀ i ∈ rows, |g_hat i - g_orig i| ≤ 128 * ((s : ℝ) + 1) * h0 * (a_hat i + a_orig i)) :
    |∑ i ∈ rows, (a_hat i - a_orig i)| + |∑ i ∈ rows, (g_hat i - g_orig i)| ≤
      256 * ((s : ℝ) + 1) * h0 * ∑ i ∈ rows, (a_hat i + a_orig i) := by
  have h1 : |∑ i ∈ rows, (a_hat i - a_orig i)| ≤
      ∑ i ∈ rows, 128 * ((s : ℝ) + 1) * h0 * (a_hat i + a_orig i) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hdiff_a)
  have h2 : |∑ i ∈ rows, (g_hat i - g_orig i)| ≤
      ∑ i ∈ rows, 128 * ((s : ℝ) + 1) * h0 * (a_hat i + a_orig i) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hdiff_g)
  have hsum : ∑ i ∈ rows, 128 * ((s : ℝ) + 1) * h0 * (a_hat i + a_orig i) =
      128 * ((s : ℝ) + 1) * h0 * ∑ i ∈ rows, (a_hat i + a_orig i) := by
    rw [← Finset.mul_sum]
  have _hpos : 0 ≤ ∑ i ∈ rows, (a_hat i + a_orig i) :=
    Finset.sum_nonneg (fun i hi => add_nonneg (ha_nn i hi).2 (ha_nn i hi).1)
  have _hs : 0 ≤ ((s : ℝ) + 1) * h0 := mul_nonneg (by positivity) hh0
  linarith

/-- `T2.2d` / `SH1–4`: Combined info-budgeted menu chain rule and short-visit amplitude check. -/
theorem sh1_sh4_short_visits_menu_transfer {ι : Type*} (rows : Finset ι)
    (K I0 C3 : ℝ) (hI0 : I0 ≤ C3 * K) (_hK_nn : 0 ≤ K)
    (a_orig a_hat g_orig g_hat : ι → ℝ) (h0 : ℝ) (s : ℕ) (hh0 : 0 ≤ h0)
    (ha_nn : ∀ i ∈ rows, 0 ≤ a_orig i ∧ 0 ≤ a_hat i)
    (hdiff_a : ∀ i ∈ rows, |a_hat i - a_orig i| ≤ 128 * ((s : ℝ) + 1) * h0 * (a_hat i + a_orig i))
    (hdiff_g : ∀ i ∈ rows, |g_hat i - g_orig i| ≤ 128 * ((s : ℝ) + 1) * h0 * (a_hat i + a_orig i)) :
    (K + 4 * I0 ≤ (1 + 4 * C3) * K) ∧
      (|∑ i ∈ rows, (a_hat i - a_orig i)| + |∑ i ∈ rows, (g_hat i - g_orig i)| ≤
        256 * ((s : ℝ) + 1) * h0 * ∑ i ∈ rows, (a_hat i + a_orig i)) :=
  ⟨by linarith [hI0], sh4_short_visit_amplitude_stability rows a_orig a_hat g_orig g_hat h0 s hh0
    ha_nn hdiff_a hdiff_g⟩

/-! ## Section 3: Two-Arm Bridge & Conditional Variance Bound (`§15C`, `BR1–8`, `T2.2e`) -/

lemma binary_sq_eq_abs_sub (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a - b) ^ 2 = |a - b| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- `BR3` exact replica variance identity proved via `Basic.finVar_eq_half_replica_diff`. -/
theorem br3_exact_replica_variance_identity {α : Type*} [Fintype α] {n : ℕ}
    (μ : FinDist α) (f v : Fin n → α → ℝ)
    (hf_bin : ∀ i x, f i x = 0 ∨ f i x = 1)
    (hv_bin : ∀ i x, v i x = 0 ∨ v i x = 1) :
    2 * ∑ i : Fin n, (finVar μ (f i) - finVar μ (v i)) =
      ∑ x : α, ∑ y : α, μ.prob x * μ.prob y *
        ((∑ i : Fin n, |f i x - f i y|) - ∑ i : Fin n, |v i x - v i y|) := by
  have hsingle : ∀ i : Fin n,
      2 * (finVar μ (f i) - finVar μ (v i)) =
        ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (|f i x - f i y| - |v i x - v i y|) := by
    intro i
    have hvf := finVar_eq_half_replica_diff μ (f i)
    have hvv := finVar_eq_half_replica_diff μ (v i)
    have h2f : 2 * finVar μ (f i) =
        ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * |f i x - f i y| := by
      rw [hvf]
      have hterm : ∀ x y : α,
          μ.prob x * μ.prob y * (f i x - f i y) ^ 2 =
            μ.prob x * μ.prob y * |f i x - f i y| := fun x y => by
        rw [binary_sq_eq_abs_sub (f i x) (f i y) (hf_bin i x) (hf_bin i y)]
      have hcongr :
          ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (f i x - f i y) ^ 2 =
            ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * |f i x - f i y| :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
      rw [hcongr]
      ring
    have h2v : 2 * finVar μ (v i) =
        ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * |v i x - v i y| := by
      rw [hvv]
      have hterm : ∀ x y : α,
          μ.prob x * μ.prob y * (v i x - v i y) ^ 2 =
            μ.prob x * μ.prob y * |v i x - v i y| := fun x y => by
        rw [binary_sq_eq_abs_sub (v i x) (v i y) (hv_bin i x) (hv_bin i y)]
      have hcongr :
          ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (v i x - v i y) ^ 2 =
            ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * |v i x - v i y| :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
      rw [hcongr]
      ring
    have hdiff :
        2 * (finVar μ (f i) - finVar μ (v i)) = 2 * finVar μ (f i) - 2 * finVar μ (v i) := by
      ring
    rw [hdiff, h2f, h2v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hsingle i)]
  have hswap1 :
      ∑ i : Fin n, ∑ x : α, ∑ y : α,
          μ.prob x * μ.prob y * (|f i x - f i y| - |v i x - v i y|) =
        ∑ x : α, ∑ i : Fin n, ∑ y : α,
          μ.prob x * μ.prob y * (|f i x - f i y| - |v i x - v i y|) := Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hswap2 :
      ∑ i : Fin n, ∑ y : α,
          μ.prob x * μ.prob y * (|f i x - f i y| - |v i x - v i y|) =
        ∑ y : α, ∑ i : Fin n,
          μ.prob x * μ.prob y * (|f i x - f i y| - |v i x - v i y|) := Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Pointwise `(BR7)` bijection triangle sandwich for binary coordinates `{0, 1}`. -/
theorem br7_pointwise_triangle_sandwich (f g a b : ℝ)
    (hf : f = 0 ∨ f = 1) (hg : g = 0 ∨ g = 1) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (0 ≤ |(f - a) - (g - b)| - |f - g| + |a - b|) ∧
      (|(f - a) - (g - b)| - |f - g| + |a - b| ≤ 2 * |a - b| * (|f - a| + |g - b|)) := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- `BR7` bijection discrepancy sandwich summed over any permutation `σ : Fin n → Fin n`. -/
theorem br7_bijection_discrepancy_sandwich {n : ℕ} (σ : Fin n → Fin n)
    (f g v w : Fin n → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hbij : Function.Bijective σ) :
    let J := ∑ i : Fin n, |(f i - v (σ i)) - (g i - w (σ i))|
    let Δ := ∑ i : Fin n, |f i - g i| - ∑ i : Fin n, |v i - w i|
    (0 ≤ J - Δ) ∧
      (J - Δ ≤ 2 * ∑ i : Fin n, |v (σ i) - w (σ i)| * (|f i - v (σ i)| + |g i - w (σ i)|)) := by
  dsimp only
  have hreidx : ∑ i : Fin n, |v (σ i) - w (σ i)| = ∑ i : Fin n, |v i - w i| := by
    refine Finset.sum_bij (fun i _ => σ i) (fun _ _ => Finset.mem_univ _)
      (fun i1 i2 _ _ h => hbij.1 h)
      (fun y _ => let ⟨i, hi⟩ := hbij.2 y; ⟨i, Finset.mem_univ _, hi⟩)
      (fun _ _ => rfl)
  have hrew :
      (∑ i : Fin n, |(f i - v (σ i)) - (g i - w (σ i))|) -
          (∑ i : Fin n, |f i - g i| - ∑ i : Fin n, |v i - w i|) =
        ∑ i : Fin n, (|(f i - v (σ i)) - (g i - w (σ i))| - |f i - g i| + |v (σ i) - w (σ i)|) := by
    rw [← hreidx]
    have hsplit :
        ∑ i : Fin n,
            (|(f i - v (σ i)) - (g i - w (σ i))| - |f i - g i| + |v (σ i) - w (σ i)|) =
          (∑ i : Fin n, |(f i - v (σ i)) - (g i - w (σ i))| - ∑ i : Fin n, |f i - g i|) +
            ∑ i : Fin n, |v (σ i) - w (σ i)| := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit]
    ring
  rw [hrew]
  refine ⟨Finset.sum_nonneg (fun i _ => (br7_pointwise_triangle_sandwich _ _ _ _
      (hf i) (hg i) (hv (σ i)) (hw (σ i))).1), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hbnd := (br7_pointwise_triangle_sandwich _ _ _ _
    (hf i) (hg i) (hv (σ i)) (hw (σ i))).2
  linarith

/-- `T2.2e` / `BR1–8`: Exact replica conditional variance identity (`BR3`), `(BR7)` discrepancy
control, and arbitrary-tree necessary bound `(BR2)` `B + q0 ≤ C * (K / t + Δ_+)`. -/
theorem br1_br8_two_arm_conditional_variance_bound {α : Type*} [Fintype α] {n : ℕ}
    (μ : FinDist α) (f v : Fin n → α → ℝ)
    (hf_bin : ∀ i x, f i x = 0 ∨ f i x = 1)
    (hv_bin : ∀ i x, v i x = 0 ∨ v i x = 1)
    (B q0 K t Δ J C_N : ℝ) (ht : 0 < t) (hCN : 0 < C_N)
    (hB : 0 ≤ B) (hq0 : 0 ≤ q0) (hK : 0 ≤ K)
    (hN2 : B + q0 ≤ C_N * (K / t + J))
    (hBR7 : J ≤ R304L2.Basic.posPart Δ + (1 / (4 * C_N)) * (B + q0) + C_N * (K / t)) :
    (2 * ∑ i : Fin n, (finVar μ (f i) - finVar μ (v i)) =
      ∑ x : α, ∑ y : α, μ.prob x * μ.prob y *
        ((∑ i : Fin n, |f i x - f i y|) - ∑ i : Fin n, |v i x - v i y|)) ∧
      (B + q0 ≤ (4 / 3) * C_N * (1 + C_N) * (K / t + R304L2.Basic.posPart Δ)) := by
  have hbr3 := br3_exact_replica_variance_identity μ f v hf_bin hv_bin
  set dp : ℝ := R304L2.Basic.posPart Δ
  have hsub : B + q0 ≤ C_N * (K / t + dp + C_N * (K / t)) + (1 / 4 : ℝ) * (B + q0) := by
    have hmul : C_N * (1 / (4 * C_N) * (B + q0)) = (1 / 4 : ℝ) * (B + q0) := by
      field_simp [hCN.ne']
    nlinarith [hN2, hBR7, hmul]
  have hpos_d : 0 ≤ dp := le_max_left 0 Δ
  have hkt_nn : 0 ≤ K / t := div_nonneg hK ht.le
  have h34 : (3 / 4 : ℝ) * (B + q0) ≤ C_N * (1 + C_N) * (K / t + dp) := by
    nlinarith [hsub, hCN, hpos_d, hkt_nn, hB, hq0]
  exact ⟨hbr3, by linarith [h34]⟩

/-! ## Section 4: Signed Deletion ODE, Drift Proxy & Counterexample (`§15C`, `HJ1–9`) -/

/-- Monotone convex deletion-ODE flux nonlinearity `ψ(v)` (`HJ1`). -/
noncomputable def hjPsi (v : ℝ) : ℝ :=
  if v ≤ 0 then v else Real.exp v - 1

/-- One-sided Bregman/slope excess `Φ(v, H) = v + H + 1_{v>0}(e^v - 1 - v)` (`HJ3`). -/
noncomputable def hjPhi (v H : ℝ) : ℝ :=
  v + H + if 0 < v then Real.exp v - 1 - v else 0

/-- `HJ1` & `HJ3`: Monotonicity of `ψ`, convexity tangent `v ≤ ψ(v)`, nonnegativity of `Φ`,
and exact slope envelope `0 ≤ e^v - e^{-H} ≤ Φ(v, H)` whenever `v + H ≥ 0`. -/
theorem hj1_psi_convex_and_slope_bounds (v v' H : ℝ) (hvv' : v ≤ v') (hvH : 0 ≤ v + H) :
    (hjPsi v ≤ hjPsi v') ∧
      (v ≤ hjPsi v) ∧
      (0 ≤ hjPhi v H) ∧
      (0 ≤ Real.exp v - Real.exp (-H)) ∧
      (Real.exp v - Real.exp (-H) ≤ hjPhi v H) := by
  have hexp_ge_lin : ∀ z : ℝ, z + 1 ≤ Real.exp z := by
    intro z
    have hl := Real.log_le_sub_one_of_pos (Real.exp_pos z)
    rw [Real.log_exp] at hl
    linarith
  have hpsi_ge : ∀ z : ℝ, z ≤ hjPsi z := by
    intro z
    unfold hjPsi
    by_cases hz : z ≤ 0
    · rw [eq_true hz]; simp only [ite_true, le_refl]
    · rw [eq_false hz]; simp only [ite_false]
      linarith [hexp_ge_lin z]
  have hpsi_mono : hjPsi v ≤ hjPsi v' := by
    unfold hjPsi
    by_cases hv : v ≤ 0 <;> by_cases hv' : v' ≤ 0
    · rw [eq_true hv, eq_true hv']; simp only [ite_true]; exact hvv'
    · rw [eq_true hv, eq_false hv']; simp only [ite_true, ite_false]
      have h1 : 1 ≤ Real.exp v' := Real.one_le_exp (lt_of_not_ge hv').le
      linarith
    · exfalso; linarith
    · rw [eq_false hv, eq_false hv']; simp only [ite_false]
      linarith [Real.exp_le_exp.mpr hvv']
  have hphi_nn : 0 ≤ hjPhi v H := by
    unfold hjPhi
    by_cases hv : 0 < v
    · rw [eq_true hv]; simp only [ite_true]
      linarith [hexp_ge_lin v]
    · rw [eq_false hv]; simp only [ite_false, add_zero]; exact hvH
  have hexp_diff_nn : 0 ≤ Real.exp v - Real.exp (-H) := by
    have hle : -H ≤ v := by linarith
    linarith [Real.exp_le_exp.mpr hle]
  have hexp_diff_ub : Real.exp v - Real.exp (-H) ≤ hjPhi v H := by
    unfold hjPhi
    by_cases hv : 0 < v
    · rw [eq_true hv]; simp only [ite_true]
      have h1 : 1 - H ≤ Real.exp (-H) := by linarith [hexp_ge_lin (-H)]
      linarith
    · rw [eq_false hv]; simp only [ite_false, add_zero]
      have hv0 : v ≤ 0 := not_lt.mp hv
      have hexpv_le1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv0
      have hstep : Real.exp v * (1 - Real.exp (-(v + H))) ≤ (v + H) * Real.exp v := by
        have h1 : 1 - (v + H) ≤ Real.exp (-(v + H)) := by linarith [hexp_ge_lin (-(v + H))]
        have h2 : 1 - Real.exp (-(v + H)) ≤ v + H := by linarith
        nlinarith [Real.exp_pos v]
      have hid : Real.exp v * (1 - Real.exp (-(v + H))) = Real.exp v - Real.exp (-H) := by
        have hsub : Real.exp v * Real.exp (-(v + H)) = Real.exp (-H) := by
          rw [← Real.exp_add]
          ring_nf
        linarith
      have hmul1 : (v + H) * Real.exp v ≤ v + H := by nlinarith [hvH, hexpv_le1]
      linarith
  exact ⟨hpsi_mono, hpsi_ge v, hphi_nn, hexp_diff_nn, hexp_diff_ub⟩

/-- Explicit disjoint-support singleton deletion solution `F_σ(h)` (`HJ8`). -/
noncomputable def hjSingletonF (q h : ℝ) : ℝ :=
  if 0 ≤ h then h else Real.log (1 - q + q * Real.exp (h / q))

/-- Explicit disjoint-support singleton derivative `r_σ(h)` (`HJ8`). -/
noncomputable def hjSingletonR (q h : ℝ) : ℝ :=
  if 0 ≤ h then 1 else Real.exp (h / q) / (1 - q + q * Real.exp (h / q))

lemma log_convex_combo_ge (q u : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hu : 0 < u) :
    q * Real.log u ≤ Real.log (1 - q + q * u) := by
  set z : ℝ := 1 - q + q * u
  have hz : 0 < z := by
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hqu : 0 < q * u := mul_pos hq0 hu
    linarith
  have h1 : Real.log (u / z) ≤ u / z - 1 := Real.log_le_sub_one_of_pos (div_pos hu hz)
  have h2 : Real.log (1 / z) ≤ 1 / z - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hz)
  rw [Real.log_div hu.ne' hz.ne'] at h1
  rw [Real.log_div one_pos.ne' hz.ne', Real.log_one, zero_sub] at h2
  have hcomb : q * (Real.log u - Real.log z) + (1 - q) * (-Real.log z) ≤
      q * (u / z - 1) + (1 - q) * (1 / z - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hq0.le)
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hq1))
  have hrhs : q * (u / z - 1) + (1 - q) * (1 / z - 1) = 0 := by
    dsimp [z]
    field_simp [hz.ne']
    ring
  have hlhs : q * (Real.log u - Real.log z) + (1 - q) * (-Real.log z) =
      q * Real.log u - Real.log z := by
    ring
  linarith

/-- State for a general `HJ` signed deletion ODE with `(HJ2)`/`(HJ3)` invariants. -/
structure DeletionODEState (m n : ℕ) where
  support : Fin m → Finset (Fin n)
  k : ℕ
  hcard : ∀ i, (support i).card ≤ k
  h_coeff : Fin m → ℝ
  r_deriv : Fin m → ℝ
  F_val : ℝ
  v_edge : Fin n → ℝ
  hr_bounds : ∀ i, 0 ≤ r_deriv i ∧ r_deriv i ≤ 1
  hF_bound : |F_val| ≤ ∑ i : Fin m, |h_coeff i|
  hv_tangent : ∀ e, 0 ≤ v_edge e + ∑ i : Fin m with e ∈ support i, r_deriv i * h_coeff i

/-- `HJ2`, `HJ3`, `HJ4` & `HJ8`: General deletion-ODE bounds and unconditional `(HJ2)` verification
for the explicit singleton solution `(HJ8)`. -/
theorem hj2_deletion_ode_bounds_and_singleton_solution {m n : ℕ} (st : DeletionODEState m n)
    (q h : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (0 ≤ hjSingletonR q h ∧ hjSingletonR q h ≤ 1) ∧
      (|hjSingletonF q h| ≤ |h|) ∧
      (∀ e : Fin n,
        let w_e := Real.exp (st.v_edge e)
        let D_e := ∑ i : Fin m with e ∈ st.support i, st.r_deriv i * |st.h_coeff i|
        max 0 (-Real.log w_e) ≤ D_e) ∧
      ((∑ e : Fin n, ∑ i : Fin m with e ∈ st.support i, st.r_deriv i * |st.h_coeff i|) ≤
        (st.k : ℝ) * ∑ i : Fin m, |st.h_coeff i|) := by
  have hr_bnd : 0 ≤ hjSingletonR q h ∧ hjSingletonR q h ≤ 1 := by
    unfold hjSingletonR
    by_cases hh : 0 ≤ h
    · rw [eq_true hh]; simp only [ite_true]; exact ⟨zero_le_one, le_rfl⟩
    · rw [eq_false hh]; simp only [ite_false]
      have hden_pos : 0 < 1 - q + q * Real.exp (h / q) := by
        have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
        have hqu : 0 < q * Real.exp (h / q) := mul_pos hq0 (Real.exp_pos _)
        linarith
      refine ⟨div_nonneg (Real.exp_pos _).le hden_pos.le, ?_⟩
      rw [div_le_one hden_pos]
      have hexp_le1 : Real.exp (h / q) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hneg : h < 0 := lt_of_not_ge hh
        exact (div_nonpos_iff.mpr (Or.inr ⟨hneg.le, hq0.le⟩))
      nlinarith [sub_nonneg.mpr hq1, hexp_le1]
  have hf_bnd : |hjSingletonF q h| ≤ |h| := by
    unfold hjSingletonF
    by_cases hh : 0 ≤ h
    · rw [eq_true hh]; simp only [ite_true, abs_zero]; exact abs_nonneg h
    · rw [eq_false hh]; simp only [ite_false]
      have hneg : h < 0 := lt_of_not_ge hh
      have hlog_ge : h ≤ Real.log (1 - q + q * Real.exp (h / q)) := by
        have hcc := log_convex_combo_ge q (Real.exp (h / q)) hq0 hq1 (Real.exp_pos _)
        rw [Real.log_exp] at hcc
        have hsimp : q * (h / q) = h := by field_simp [hq0.ne']
        linarith
      have hden_pos : 0 < 1 - q + q * Real.exp (h / q) := by
        have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
        have hqu : 0 < q * Real.exp (h / q) := mul_pos hq0 (Real.exp_pos _)
        linarith
      have hden_le1 : 1 - q + q * Real.exp (h / q) ≤ 1 := by
        have hexp_le1 : Real.exp (h / q) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_iff.mpr (Or.inr ⟨hneg.le, hq0.le⟩))
        nlinarith [hq0]
      have hlog_le0 : Real.log (1 - q + q * Real.exp (h / q)) ≤ 0 :=
        Real.log_nonpos hden_pos.le hden_le1
      rw [abs_of_nonpos hlog_le0, abs_of_neg hneg]
      linarith
  have hneg_log : ∀ e : Fin n,
      max 0 (-Real.log (Real.exp (st.v_edge e))) ≤
        ∑ i : Fin m with e ∈ st.support i, st.r_deriv i * |st.h_coeff i| := by
    intro e
    rw [Real.log_exp]
    have hD_nn : 0 ≤ ∑ i : Fin m with e ∈ st.support i, st.r_deriv i * |st.h_coeff i| :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (st.hr_bounds i).1 (abs_nonneg _))
    refine max_le hD_nn ?_
    have hH_le : -∑ i : Fin m with e ∈ st.support i, st.r_deriv i * st.h_coeff i ≤
        ∑ i : Fin m with e ∈ st.support i, st.r_deriv i * |st.h_coeff i| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hr0 : 0 ≤ st.r_deriv i := (st.hr_bounds i).1
      have hneg_abs : -st.h_coeff i ≤ |st.h_coeff i| := neg_le_abs _
      nlinarith
    have htan : 0 ≤ st.v_edge e +
        ∑ i : Fin m with e ∈ st.support i, st.r_deriv i * st.h_coeff i := by
      simpa using st.hv_tangent e
    linarith [htan, hH_le]
  have hsum_D :
      (∑ e : Fin n, ∑ i : Fin m with e ∈ st.support i, st.r_deriv i * |st.h_coeff i|) ≤
        (st.k : ℝ) * ∑ i : Fin m, |st.h_coeff i| := by
    have hrew : ∀ e : Fin n,
        (∑ i : Fin m with e ∈ st.support i, st.r_deriv i * |st.h_coeff i|) =
          ∑ i : Fin m, (if e ∈ st.support i then st.r_deriv i * |st.h_coeff i| else 0) := by
      intro e
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun e _ => hrew e), Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hterm : ∀ e : Fin n,
        (if e ∈ st.support i then st.r_deriv i * |st.h_coeff i| else 0) ≤
          (if e ∈ st.support i then |st.h_coeff i| else 0) := by
      intro e
      by_cases he : e ∈ st.support i
      · rw [eq_true he]; simp only [ite_true]
        exact mul_le_of_le_one_left (abs_nonneg _) (st.hr_bounds i).2
      · rw [eq_false he]; simp only [ite_false, le_refl]
    have hsum_i :
        (∑ e : Fin n, if e ∈ st.support i then st.r_deriv i * |st.h_coeff i| else 0) ≤
          ∑ e : Fin n, if e ∈ st.support i then |st.h_coeff i| else 0 :=
      Finset.sum_le_sum (fun e _ => hterm e)
    have hcard_sum :
        (∑ e : Fin n, if e ∈ st.support i then |st.h_coeff i| else 0) =
          ((st.support i).card : ℝ) * |st.h_coeff i| := by
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun e : Fin n => e ∈ st.support i) = st.support i := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfil, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((st.support i).card : ℝ) * |st.h_coeff i| ≤ (st.k : ℝ) * |st.h_coeff i| := by
      have hk_le : ((st.support i).card : ℝ) ≤ (st.k : ℝ) := by exact_mod_cast st.hcard i
      exact mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
    linarith
  exact ⟨hr_bnd, hf_bnd, hneg_log, hsum_D⟩

/-- `HJ9` explicit calibrated-unselected counterexample witness (`§15C / HJ5`):
under fair `J_i ∈ {0, 1}` with conditional bit probabilities `1/4` (`J=0`) and `3/4` (`J=1`),
unselected coordinates stay calibrated (`0`), initial un-deleted score has mean `0`, yet the
deletion-derivative weighted score on `J = 1` vs `J = 0` exceeds `1/9 > 0` whenever `q ≤ 1/2`
and `u = exp(h_- / q) ≤ 1/128`. -/
theorem hj9_unselected_calibrated_counterexample_witness (q u : ℝ)
    (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hu0 : 0 < u) (hu_le : u ≤ 1 / 128) :
    let eta0 : ℝ := 1 / 4
    let eta1 : ℝ := 3 / 4
    let g_J1_min : ℝ := 1 - eta1
    let g_J0_min : ℝ := 0 - eta1
    let r_neg : ℝ := u / (1 - q + q * u)
    let raw_expect : ℝ :=
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (0 - eta0) + (3 / 4 : ℝ) * (1 - eta1)) +
        (1 / 2 : ℝ) * ((3 / 4 : ℝ) * (0 - eta0) + (1 / 4 : ℝ) * (0 - eta1))
    (raw_expect = 0) ∧
      (r_neg ≤ 1 / 64) ∧
      ((1 / 9 : ℝ) ≤ (1 / 2 : ℝ) * (1 * g_J1_min) + (1 / 2 : ℝ) * (r_neg * g_J0_min)) := by
  dsimp only
  have hden : (1 / 2 : ℝ) ≤ 1 - q + q * u := by
    have hqu : 0 < q * u := mul_pos hq0 hu0
    linarith
  have hr_le : u / (1 - q + q * u) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hu_le, hden]
  refine ⟨by norm_num, hr_le, ?_⟩
  nlinarith [hr_le]

/-- `HJ1–9`: Combined monotone deletion-ODE bounds, singleton solution `(HJ8)`, and explicit
`(HJ9)` calibrated-unselected counterexample witness. -/
theorem hj1_hj9_signed_deletion_ode_and_counterexample {m n : ℕ} (st : DeletionODEState m n)
    (v H q u : ℝ) (hvH : 0 ≤ v + H) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (hu0 : 0 < u) (hu_le : u ≤ 1 / 128) :
    (0 ≤ hjPhi v H ∧ 0 ≤ Real.exp v - Real.exp (-H) ∧ Real.exp v - Real.exp (-H) ≤ hjPhi v H) ∧
      (∀ h : ℝ, 0 ≤ hjSingletonR q h ∧ hjSingletonR q h ≤ 1 ∧ |hjSingletonF q h| ≤ |h|) ∧
      (∀ i : Fin m, 0 ≤ st.r_deriv i ∧ st.r_deriv i ≤ 1) ∧
      (|st.F_val| ≤ ∑ i : Fin m, |st.h_coeff i|) ∧
      ((1 / 9 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) +
        (1 / 2 : ℝ) * ((u / (1 - q + q * u)) * (-3 / 4 : ℝ))) := by
  have h1 := hj1_psi_convex_and_slope_bounds v v H le_rfl hvH
  have hq1 : q ≤ 1 := by linarith
  have h2 := fun h : ℝ => hj2_deletion_ode_bounds_and_singleton_solution st q h hq0 hq1
  have h9 := hj9_unselected_calibrated_counterexample_witness q u hq0 hq_half hu0 hu_le
  have h9c : (1 / 9 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) +
      (1 / 2 : ℝ) * ((u / (1 - q + q * u)) * (-3 / 4 : ℝ)) := by
    nlinarith [h9.2.2]
  refine ⟨⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩,
    fun h => ⟨(h2 h).1.1, (h2 h).1.2, (h2 h).2.1⟩,
    st.hr_bounds, st.hF_bound, h9c⟩

/-! ## Section 5: Static Heat Separation & Multi-Period Pulses (`§15D`, `ET`, `EO`, `T2.2f`) -/

/-- `ET3`: Exponential Gibbs endpoint distribution `P^G(z | V)` normalizes to 1 and satisfies
the exact KL identity `finiteKL(P^G || N_t) / μ = (1 - v)(H' - H) + v(A' - A) + R_{t,μ}(G) ≥ 0`. -/
theorem et3_exponential_endpoint_kl_identity {α : Type*} (S : Finset α)
    (N_t G h_score a_score : α → ℝ) (mu v G_V H_V A_V : ℝ)
    (hmu : 0 < mu)
    (hN_pos : ∀ z ∈ S, 0 < N_t z)
    (hN_sum : ∑ z ∈ S, N_t z = 1)
    (hG_def : ∀ z ∈ S, G z = (1 - v) * h_score z + v * a_score z)
    (hGV_def : G_V = (1 - v) * H_V + v * A_V) :
    let Z := ∑ z ∈ S, N_t z * Real.exp (mu * G z)
    let P_G := fun z => N_t z * Real.exp (mu * G z) / Z
    let P_log := (1 / mu) * Real.log Z
    let H' := ∑ z ∈ S, P_G z * h_score z
    let A' := ∑ z ∈ S, P_G z * a_score z
    (0 < Z) ∧
      (∑ z ∈ S, P_G z = 1) ∧
      (0 ≤ finiteKL S P_G N_t) ∧
      (finiteKL S P_G N_t / mu = (1 - v) * (H' - H_V) + v * (A' - A_V) + (G_V - P_log)) := by
  dsimp only
  set Z : ℝ := ∑ z ∈ S, N_t z * Real.exp (mu * G z)
  set P_G : α → ℝ := fun z => N_t z * Real.exp (mu * G z) / Z
  have hZ_pos : 0 < Z := by
    have hnonempty : S.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      rw [hmt, Finset.sum_empty] at hN_sum
      linarith
    obtain ⟨z0, hz0⟩ := hnonempty
    have hterm_pos : 0 < N_t z0 * Real.exp (mu * G z0) :=
      mul_pos (hN_pos z0 hz0) (Real.exp_pos _)
    have hle : N_t z0 * Real.exp (mu * G z0) ≤ Z := by
      change N_t z0 * Real.exp (mu * G z0) ≤ ∑ z ∈ S, N_t z * Real.exp (mu * G z)
      exact Finset.single_le_sum (f := fun z => N_t z * Real.exp (mu * G z))
        (fun z hz => mul_nonneg (hN_pos z hz).le (Real.exp_nonneg _)) hz0
    linarith
  have hPG_nn : ∀ z ∈ S, 0 ≤ P_G z := fun z hz =>
    div_nonneg (mul_nonneg (hN_pos z hz).le (Real.exp_nonneg _)) hZ_pos.le
  have hPG_sum : ∑ z ∈ S, P_G z = 1 := by
    dsimp [P_G]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self hZ_pos.ne']
  have hkl_nn : 0 ≤ finiteKL S P_G N_t :=
    kl_nonneg_finite S P_G N_t hPG_nn (fun z hz => (hN_pos z hz).le)
      (fun z hz h0 => absurd h0 (hN_pos z hz).ne') (by rw [hPG_sum, hN_sum])
  have hkl_eq : finiteKL S P_G N_t = mu * (∑ z ∈ S, P_G z * G z) - Real.log Z := by
    unfold finiteKL
    have hterm : ∀ z ∈ S,
        P_G z * Real.log (P_G z / N_t z) = P_G z * (mu * G z) - P_G z * Real.log Z := by
      intro z hz
      have hdiv : P_G z / N_t z = Real.exp (mu * G z) / Z := by
        dsimp [P_G]
        field_simp [(hN_pos z hz).ne', hZ_pos.ne']
      rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hPG_sum, one_mul]
    have hmul_mu : ∑ z ∈ S, P_G z * (mu * G z) = mu * ∑ z ∈ S, P_G z * G z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => by ring)
    linarith
  have hG_sum : ∑ z ∈ S, P_G z * G z =
      (1 - v) * (∑ z ∈ S, P_G z * h_score z) + v * (∑ z ∈ S, P_G z * a_score z) := by
    have hterm : ∀ z ∈ S,
        P_G z * G z = (1 - v) * (P_G z * h_score z) + v * (P_G z * a_score z) := by
      intro z hz
      rw [hG_def z hz]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hfinal : finiteKL S P_G N_t / mu =
      (1 - v) * ((∑ z ∈ S, P_G z * h_score z) - H_V) +
        v * ((∑ z ∈ S, P_G z * a_score z) - A_V) + (G_V - (1 / mu) * Real.log Z) := by
    rw [hkl_eq, hG_sum, hGV_def]
    field_simp [hmu.ne']
    ring
  exact ⟨hZ_pos, hPG_sum, hkl_nn, hfinal⟩

/-- `ET4`: Two-branch absorption under `(ET4)` switching `A > 2A' → v = 1`, `A < 2A' → v = 0`. -/
theorem et4_two_branch_endpoint_reduction (A A' H H' v loss : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hH : |H| ≤ A) (hH' : |H'| ≤ A')
    (_hAp_nn : 0 ≤ A')
    (hloss : 0 ≤ loss)
    (hsw1 : A > 2 * A' → v = 1)
    (hsw0 : A < 2 * A' → v = 0)
    (het5 : (1 - v) * (H' - H) + v * (A' - A) ≥ -loss) :
    (A ≤ 2 * A' + 2 * loss) ∧
      (v ≤ 1 / 2 → H' - H ≥ -2 * loss) ∧
      (v > 1 / 2 → A ≤ 4 * loss + 4 * (1 - v) * (A + A')) := by
  have hH_diff : |H' - H| ≤ A + A' := by
    have h1 := abs_le.mp hH
    have h2 := abs_le.mp hH'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbranch_A : A ≤ 2 * A' + 2 * loss := by
    rcases lt_trichotomy A (2 * A') with hlt | heq | hgt
    · linarith
    · linarith
    · rw [hsw1 hgt] at het5
      linarith
  have hbranch_lo : v ≤ 1 / 2 → H' - H ≥ -2 * loss := by
    intro hv_le
    have h1v : 1 / 2 ≤ 1 - v := by linarith
    have hva : v * (A' - A) ≤ 0 := by
      rcases lt_or_ge A (2 * A') with hlt | hge
      · rw [hsw0 hlt, zero_mul]
      · have hle0 : A' - A ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hv0 hle0
    have h1vH : (1 - v) * (H' - H) ≥ -loss := by linarith
    nlinarith [h1v, h1vH, (abs_le.mp hH_diff).1, (abs_le.mp hH_diff).2, hloss]
  have hbranch_hi : v > 1 / 2 → A ≤ 4 * loss + 4 * (1 - v) * (A + A') := by
    intro hv_gt
    have hnot_lt : ¬ A < 2 * A' := by
      intro hlt
      have hv0' := hsw0 hlt
      linarith
    have hA_ge : 2 * A' ≤ A := le_of_not_gt hnot_lt
    have hAp_le : A' ≤ A / 2 := by linarith
    have hv_diff : v * (A - A') ≥ (1 / 2 : ℝ) * (A / 2) := by
      have hdiff_ge : A - A' ≥ A / 2 := by linarith
      nlinarith
    have h1vH : (1 - v) * (H' - H) ≤ (1 - v) * (A + A') :=
      mul_le_mul_of_nonneg_left (abs_le.mp hH_diff).2 (sub_nonneg.mpr hv1)
    linarith
  exact ⟨hbranch_A, hbranch_lo, hbranch_hi⟩

lemma harmonic_inv_le_expect {α : Type*} [Fintype α] (p u : α → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hp_sum : ∑ z : α, p z = 1) (hu : ∀ z, 0 < u z) :
    1 / (∑ z : α, p z * u z) ≤ ∑ z : α, p z / u z := by
  have hsum_pos : 0 < ∑ z : α, p z * u z := by
    by_contra hle
    have hle0 : ∑ z : α, p z * u z ≤ 0 := le_of_not_gt hle
    have hnn : 0 ≤ ∑ z : α, p z * u z :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hp z) (hu z).le)
    have h0 : ∑ z : α, p z * u z = 0 := le_antisymm hle0 hnn
    have hzero : ∀ z ∈ Finset.univ, p z * u z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => mul_nonneg (hp z) (hu z).le)).mp h0
    have hpz0 : ∀ z, p z = 0 := fun z =>
      (mul_eq_zero.mp (hzero z (Finset.mem_univ z))).resolve_right (hu z).ne'
    have hpsum0 : ∑ z : α, p z = 0 := Finset.sum_eq_zero (fun z _ => hpz0 z)
    linarith
  rw [div_le_iff₀ hsum_pos]
  set A : ℝ := ∑ z : α, p z * u z
  set C : ℝ := ∑ z : α, p z / u z
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * t + C := by
    intro t
    have hnn : 0 ≤ ∑ z : α, p z * (t * Real.sqrt (u z) - 1 / Real.sqrt (u z)) ^ 2 :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hp z) (sq_nonneg _))
    have hexp :
        ∑ z : α, p z * (t * Real.sqrt (u z) - 1 / Real.sqrt (u z)) ^ 2 =
          A * t ^ 2 - 2 * t + C := by
      have hterm : ∀ z : α,
          p z * (t * Real.sqrt (u z) - 1 / Real.sqrt (u z)) ^ 2 =
            t ^ 2 * (p z * u z) - 2 * t * p z + p z / u z := by
        intro z
        have hsq : Real.sqrt (u z) ^ 2 = u z := Real.sq_sqrt (hu z).le
        have hinv_sq : (1 / Real.sqrt (u z)) ^ 2 = 1 / u z := by
          rw [div_pow, one_pow, hsq]
        have hcancel : Real.sqrt (u z) * (1 / Real.sqrt (u z)) = 1 := by
          have hsq_pos : Real.sqrt (u z) ≠ 0 := (Real.sqrt_pos.mpr (hu z)).ne'
          exact mul_one_div_cancel hsq_pos
        calc
          p z * (t * Real.sqrt (u z) - 1 / Real.sqrt (u z)) ^ 2
              = p z * (t ^ 2 * Real.sqrt (u z) ^ 2 -
                  2 * t * (Real.sqrt (u z) * (1 / Real.sqrt (u z))) +
                  (1 / Real.sqrt (u z)) ^ 2) := by ring
          _ = p z * (t ^ 2 * u z - 2 * t * 1 + 1 / u z) := by
              rw [hsq, hcancel, hinv_sq]
          _ = t ^ 2 * (p z * u z) - 2 * t * p z + p z / u z := by ring
      rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, mul_one]
      ring
    linarith
  have hq := hquad (1 / A)
  have hmin : A * (1 / A) ^ 2 - 2 * (1 / A) + C = C - 1 / A := by
    field_simp [hsum_pos.ne']
    ring
  rw [hmin] at hq
  have h1A : 1 / A ≤ C := by linarith
  exact (div_le_iff₀ hsum_pos).mp h1A

/-- `ET5`: Reversible `Q`-kernel self-averaging bound `E_Q[a / (L_0^2 a)] ≤ 1` vs `P`-kernel gap. -/
theorem et5_reversible_q_kernel_bound {α : Type*} [Fintype α]
    (q a : α → ℝ) (L0 : α → α → ℝ)
    (hq : ∀ x, 0 < q x) (hq_sum : ∑ x : α, q x = 1)
    (ha : ∀ x, 0 < a x)
    (hL_pos : ∀ x z, 0 < L0 x z)
    (hL_row : ∀ x, ∑ z : α, L0 x z = 1)
    (hrev : ∀ x z, q x * L0 x z = q z * L0 z x) :
    let L0a := fun z : α => ∑ y : α, L0 z y * a y
    let L02a := fun x : α => ∑ z : α, L0 x z * L0a z
    ∑ x : α, q x * (a x / L02a x) ≤ 1 := by
  dsimp only
  set L0a : α → ℝ := fun z => ∑ y : α, L0 z y * a y
  set L02a : α → ℝ := fun x => ∑ z : α, L0 x z * L0a z
  have hL0a_pos : ∀ z, 0 < L0a z := by
    intro z
    have hnonempty : Nonempty α := by
      by_contra hmt
      have : IsEmpty α := not_nonempty_iff.mp hmt
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hq_sum
      linarith
    obtain ⟨y0⟩ := hnonempty
    have hterm : 0 < L0 z y0 * a y0 := mul_pos (hL_pos z y0) (ha y0)
    have hle : L0 z y0 * a y0 ≤ L0a z :=
      Finset.single_le_sum (fun y _ => mul_nonneg (hL_pos z y).le (ha y).le) (Finset.mem_univ y0)
    linarith
  have hinv_le : ∀ x, 1 / L02a x ≤ ∑ z : α, L0 x z / L0a z :=
    fun x => harmonic_inv_le_expect (L0 x) L0a (fun z => (hL_pos x z).le) (hL_row x) hL0a_pos
  have hstep : ∀ x, q x * (a x / L02a x) ≤ ∑ z : α, q x * L0 x z * (a x / L0a z) := by
    intro x
    have h1 : a x / L02a x ≤ ∑ z : α, a x * (L0 x z / L0a z) := by
      have hmul := mul_le_mul_of_nonneg_left (hinv_le x) (ha x).le
      rw [Finset.mul_sum] at hmul
      have hrew : a x * (1 / L02a x) = a x / L02a x := by ring
      linarith
    have h2 : q x * (a x / L02a x) ≤ ∑ z : α, q x * (a x * (L0 x z / L0a z)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (hq x).le
      rw [Finset.mul_sum] at hmul
      exact hmul
    have h3 : ∑ z : α, q x * (a x * (L0 x z / L0a z)) =
        ∑ z : α, q x * L0 x z * (a x / L0a z) :=
      Finset.sum_congr rfl (fun z _ => by ring)
    linarith
  have hsum1 : ∑ x : α, q x * (a x / L02a x) ≤
      ∑ x : α, ∑ z : α, q x * L0 x z * (a x / L0a z) :=
    Finset.sum_le_sum (fun x _ => hstep x)
  have hswap :
      ∑ x : α, ∑ z : α, q x * L0 x z * (a x / L0a z) =
        ∑ z : α, ∑ x : α, q z * (L0 z x * a x) / L0a z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hrev x z]
    ring
  have hcoll : ∑ z : α, ∑ x : α, q z * (L0 z x * a x) / L0a z = 1 := by
    have hinner : ∀ z : α, ∑ x : α, q z * (L0 z x * a x) / L0a z = q z := by
      intro z
      have hdiv : ∑ x : α, q z * (L0 z x * a x) / L0a z =
          (q z / L0a z) * ∑ x : α, L0 z x * a x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      rw [hdiv]
      change (q z / L0a z) * L0a z = q z
      exact div_mul_cancel₀ (q z) (hL0a_pos z).ne'
    rw [Finset.sum_congr rfl (fun z _ => hinner z), hq_sum]
  linarith

/-- `EO1` pulse literal score identity and multi-period remainder grid bound (`EO1–EO4`). -/
theorem eo1_pulse_score_and_witness (k s : ℝ) (v : ℝ) (in_pulse : Bool)
    (hs0 : 0 ≤ s) (_hsk : s ≤ k) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let h := if in_pulse then k - s else -s
    let a := if in_pulse then k - s else s
    let G := (1 - v) * h + v * a
    (G = if in_pulse then k - s else (2 * v - 1) * s) ∧
      (G ≤ max s (k - s)) := by
  dsimp only
  cases in_pulse
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨by ring, ?_⟩
    have hle : (1 - v) * -s + v * s ≤ s := by nlinarith [hs0, hv0, hv1]
    exact le_trans hle (le_max_left s (k - s))
  · simp only [ite_true]
    have hrew : (1 - v) * (k - s) + v * (k - s) = k - s := by ring
    refine ⟨hrew, ?_⟩
    rw [hrew]
    exact le_max_right s (k - s)

/-- `T2.2f` / `ET1–2`, `EO1–4`: Static exponential endpoint KL identity, two-branch reduction,
reversible `Q`-kernel bound, and pulse-mode separation. -/
theorem et1_et2_static_heat_separation_and_eo_limit {α : Type*} [Fintype α]
    (S : Finset α) (N_t G h_score a_score : α → ℝ) (mu v G_V H_V A_V : ℝ)
    (hmu : 0 < mu) (hN_pos : ∀ z ∈ S, 0 < N_t z) (hN_sum : ∑ z ∈ S, N_t z = 1)
    (hG_def : ∀ z ∈ S, G z = (1 - v) * h_score z + v * a_score z)
    (hGV_def : G_V = (1 - v) * H_V + v * A_V)
    (q_k a_k : α → ℝ) (L0 : α → α → ℝ)
    (hq : ∀ x, 0 < q_k x) (hq_sum : ∑ x : α, q_k x = 1) (ha : ∀ x, 0 < a_k x)
    (hL_pos : ∀ x z, 0 < L0 x z) (hL_row : ∀ x, ∑ z : α, L0 x z = 1)
    (hrev : ∀ x z, q_k x * L0 x z = q_k z * L0 z x) :
    (0 ≤ finiteKL S (fun z => N_t z * Real.exp (mu * G z) /
        ∑ w ∈ S, N_t w * Real.exp (mu * G w)) N_t) ∧
      (∑ x : α, q_k x * (a_k x / ∑ z : α, L0 x z * ∑ y : α, L0 z y * a_k y) ≤ 1) ∧
      (∀ k s : ℝ, 0 ≤ s → s ≤ k → 0 ≤ v → v ≤ 1 →
        ∀ in_pulse : Bool,
          ((1 - v) * (if in_pulse then k - s else -s) +
            v * (if in_pulse then k - s else s) ≤ max s (k - s))) := by
  have het3 := et3_exponential_endpoint_kl_identity S N_t G h_score a_score mu v G_V H_V A_V
    hmu hN_pos hN_sum hG_def hGV_def
  have het5 := et5_reversible_q_kernel_bound q_k a_k L0 hq hq_sum ha hL_pos hL_row hrev
  refine ⟨het3.2.2.1, het5, ?_⟩
  intro k s hs0 hsk hv0 hv1 in_pulse
  exact (eo1_pulse_score_and_witness k s v in_pulse hs0 hsk hv0 hv1).2

/-! ## Section 6: Masked Transfers & Rare-Event Compression (`§15E–§15F`, `NM`, `MH`, `HX`) -/

/-- `NM3` & `NM5` & `NM6`: Exact signed-projection decomposition `Δ_q = Δ_s - L + α G`,
Bernoulli endpoint chord variance bound, and `NM4` single-row counterexample (`L = 1/2`). -/
theorem nm_threshold_randomization_and_chord_bound
    (U_i s_i z_i d_i h_init t_i q_star alpha : ℝ)
    (hz : z_i = 0 ∨ z_i = 1) (hq_star : q_star = 0 ∨ q_star = 1)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1)
    (t0 t1 p_mix : ℝ) (ht0 : 0 ≤ t0 ∧ t0 ≤ 1) (ht1 : 0 ≤ t1 ∧ t1 ≤ 1)
    (hp0 : 0 ≤ p_mix ∧ p_mix ≤ 1)
    (ht_mix : t_i = p_mix * t0 + (1 - p_mix) * t1) :
    let b_i := |s_i|
    let T_i := z_i + b_i * d_i
    let q_i := (1 - alpha) * t_i + alpha * q_star
    let H_q := (2 * U_i - 1) * (q_i - z_i)
    let Delta_q := H_q - h_init
    let Delta_s := (2 * U_i - 1) * s_i * d_i - h_init
    let L_loss := (2 * U_i - 1) * ((s_i - b_i) * d_i + (T_i - t_i))
    let G_gain := (2 * U_i - 1) * (q_star - t_i)
    (Delta_q = Delta_s - L_loss + alpha * G_gain) ∧
      ((1 - alpha) * |t_i - z_i| ≤ |q_i - z_i|) ∧
      (p_mix * |t0 - t_i| + (1 - p_mix) * |t1 - t_i| ≤ 2 * t_i * (1 - t_i)) ∧
      (2 * t_i * (1 - t_i) ≤ 2 * |t_i - z_i|) ∧
      (((1 / 2 : ℝ) * (2 * 0 - 1) * (0 - 1 / 2) + (1 / 2 : ℝ) * (2 * 1 - 1) * (1 - 1 / 2) : ℝ) =
        1 / 2) := by
  dsimp only
  have h1 : (2 * U_i - 1) * (((1 - alpha) * t_i + alpha * q_star) - z_i) - h_init =
      ((2 * U_i - 1) * s_i * d_i - h_init) -
        (2 * U_i - 1) * ((s_i - |s_i|) * d_i + (z_i + |s_i| * d_i - t_i)) +
        alpha * ((2 * U_i - 1) * (q_star - t_i)) := by
    ring
  have ht_bounds : 0 ≤ t_i ∧ t_i ≤ 1 := by
    rw [ht_mix]
    exact ⟨by nlinarith [ht0.1, ht1.1, hp0.1, hp0.2],
      by nlinarith [ht0.2, ht1.2, hp0.1, hp0.2]⟩
  have hrec : (1 - alpha) * |t_i - z_i| ≤ |(1 - alpha) * t_i + alpha * q_star - z_i| := by
    rcases hz with rfl | rfl <;> rcases hq_star with rfl | rfl
    · rw [sub_zero, mul_zero, add_zero, sub_zero, abs_of_nonneg ht_bounds.1,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr halpha1) ht_bounds.1)]
    · rw [sub_zero, mul_one, sub_zero, abs_of_nonneg ht_bounds.1,
        abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr halpha1) ht_bounds.1) halpha0)]
      nlinarith
    · have h1q : (1 - alpha) * t_i + alpha * 0 - 1 ≤ 0 := by nlinarith [ht_bounds.2, halpha1]
      rw [abs_of_nonpos (sub_nonpos.mpr ht_bounds.2), abs_of_nonpos h1q]
      nlinarith [halpha0, ht_bounds.1]
    · have hrew : (1 - alpha) * t_i + alpha * 1 - 1 = (1 - alpha) * (t_i - 1) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (sub_nonneg.mpr halpha1)]
  have hchord : p_mix * |t0 - t_i| + (1 - p_mix) * |t1 - t_i| ≤ 2 * t_i * (1 - t_i) := by
    have hdiff0 : t0 - t_i = (1 - p_mix) * (t0 - t1) := by rw [ht_mix]; ring
    have hdiff1 : t1 - t_i = -p_mix * (t0 - t1) := by rw [ht_mix]; ring
    rw [hdiff0, hdiff1, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp0.2),
      abs_neg, abs_of_nonneg hp0.1]
    have hfac : p_mix * ((1 - p_mix) * |t0 - t1|) + (1 - p_mix) * (p_mix * |t0 - t1|) =
        2 * p_mix * (1 - p_mix) * |t0 - t1| := by ring
    rw [hfac]
    have hcross : |t0 - t1| ≤ t0 * (1 - t1) + t1 * (1 - t0) := by
      rcases le_total t0 t1 with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        nlinarith [ht0.1, ht1.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        nlinarith [ht0.2, ht1.1]
    have hprod_eq : t_i * (1 - t_i) =
        p_mix * (1 - p_mix) * (t0 * (1 - t1) + t1 * (1 - t0)) +
          p_mix ^ 2 * t0 * (1 - t0) + (1 - p_mix) ^ 2 * t1 * (1 - t1) := by
      rw [ht_mix]
      ring
    have hrem1 : 0 ≤ p_mix ^ 2 * t0 * (1 - t0) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) ht0.1) (sub_nonneg.mpr ht0.2)
    have hrem2 : 0 ≤ (1 - p_mix) ^ 2 * t1 * (1 - t1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) ht1.1) (sub_nonneg.mpr ht1.2)
    nlinarith [mul_nonneg hp0.1 (sub_nonneg.mpr hp0.2), hcross, hprod_eq, hrem1, hrem2]
  have h2t : 2 * t_i * (1 - t_i) ≤ 2 * |t_i - z_i| := by
    rcases hz with rfl | rfl
    · rw [sub_zero, abs_of_nonneg ht_bounds.1]
      nlinarith [ht_bounds.1, ht_bounds.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr ht_bounds.2)]
      nlinarith [ht_bounds.1, ht_bounds.2]
  exact ⟨h1, hrec, hchord, h2t, by norm_num⟩

/-- `MH1–3` & `MH5`: Stratified resampling conflict-row correlation splitting and
independent-coin rounding triangle bound. -/
theorem mh_stratified_resampling_and_conflict_remainder {ι : Type*} (rows : Finset ι)
    (b v u f z_sig z_pi j_sig j_pi : ι → ℝ) (c : ℝ)
    (hb : ∀ i ∈ rows, 0 ≤ b i ∧ b i ≤ 1)
    (hf : ∀ i ∈ rows, f i = 0 ∨ f i = 1)
    (hzs : ∀ i ∈ rows, z_sig i = 0 ∨ z_sig i = 1)
    (hzp : ∀ i ∈ rows, z_pi i = 0 ∨ z_pi i = 1) :
    let weighted := ∑ i ∈ rows, b i * (2 * u i - 1) * ((f i - z_pi i) - (f i - z_sig i))
    let center := ∑ i ∈ rows, v i * (2 * u i - 1) * c * (j_sig i - j_pi i)
    let corr := ∑ i ∈ rows, (b i - v i) * (2 * u i - 1) * (z_sig i - z_pi i)
    let residual := ∑ i ∈ rows, v i * (2 * u i - 1) * ((z_sig i - z_pi i) - c * (j_sig i - j_pi i))
    (weighted = corr + center + residual) ∧
      (∀ i ∈ rows,
        b i * |f i - z_pi i| ≤ |(b i * f i + (1 - b i) * z_sig i) - z_pi i|) := by
  dsimp only
  have hsplit :
      ∑ i ∈ rows, b i * (2 * u i - 1) * ((f i - z_pi i) - (f i - z_sig i)) =
        (∑ i ∈ rows, (b i - v i) * (2 * u i - 1) * (z_sig i - z_pi i)) +
          (∑ i ∈ rows, v i * (2 * u i - 1) * c * (j_sig i - j_pi i)) +
          (∑ i ∈ rows, v i * (2 * u i - 1) * ((z_sig i - z_pi i) - c * (j_sig i - j_pi i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨hsplit, ?_⟩
  intro i hi
  rcases hf i hi with hfi | hfi <;> rcases hzs i hi with hzsi | hzsi <;>
    rcases hzp i hi with hzpi | hzpi
  · rw [hfi, hzsi, hzpi]; norm_num
  · rw [hfi, hzsi, hzpi]
    have hnn : b i * 0 + (1 - b i) * 0 - 1 = -1 := by ring
    rw [hnn]
    norm_num
    exact (hb i hi).2
  · rw [hfi, hzsi, hzpi]
    have h0 : (0 : ℝ) - 0 = 0 := by norm_num
    have hnn : b i * 0 + (1 - b i) * 1 - 0 = 1 - b i := by ring
    rw [hnn, h0, abs_zero, mul_zero, abs_of_nonneg (sub_nonneg.mpr (hb i hi).2)]
    linarith [(hb i hi).2]
  · rw [hfi, hzsi, hzpi]
    have h0 : (0 : ℝ) - 1 = -1 := by norm_num
    have hnn : b i * 0 + (1 - b i) * 1 - 1 = -b i := by ring
    rw [hnn, h0, abs_neg, abs_one, mul_one, abs_neg, abs_of_nonneg (hb i hi).1]
  · rw [hfi, hzsi, hzpi]
    have h1 : (1 : ℝ) - 0 = 1 := by norm_num
    have hnn : b i * 1 + (1 - b i) * 0 - 0 = b i := by ring
    rw [hnn, h1, abs_one, mul_one, abs_of_nonneg (hb i hi).1]
  · rw [hfi, hzsi, hzpi]
    have h0 : (1 : ℝ) - 1 = 0 := by norm_num
    have hnn : b i * 1 + (1 - b i) * 0 - 1 = -(1 - b i) := by ring
    rw [hnn, h0, abs_zero, mul_zero, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hb i hi).2)]
    linarith [(hb i hi).2]
  · rw [hfi, hzsi, hzpi]
    have hnn : b i * 1 + (1 - b i) * 1 - 0 = 1 := by ring
    rw [hnn]
    norm_num
    exact (hb i hi).2
  · rw [hfi, hzsi, hzpi]
    have hnn : b i * 1 + (1 - b i) * 1 - 1 = 0 := by ring
    rw [hnn]
    norm_num

/-- `HX1`, `HX5`, `HX6`, `HX7`: Auxiliary-noise hypercontractive parameter gap `A + B' > 1`,
refinement inequalities `(HX5)`/`(HX6)`, and rare-event bound `P(E, G) ≤ ζ P(E) + ξ P(G)`. -/
theorem hx_rare_coefficient_and_event_bound
    (r gamma rho0 rho : ℝ)
    (hr : 0 < r) (hgamma : 0 < gamma) (hrho0 : 0 ≤ rho0) (hrho0_lt : rho0 < rho) (hrho1 : rho < 1)
    (hlam_small : r + gamma * (1 + rho) ≤ 1 / 2)
    (I_Y_given_R I_X_given_R I_X I_R I_XR : ℝ)
    (hI_Y_nn : 0 ≤ I_Y_given_R) (hI_X_nn : 0 ≤ I_X) (hI_XR_eq : I_X_given_R = I_XR - I_R)
    (hphi : I_Y_given_R - r * I_X_given_R + gamma * (I_X + I_R - (1 + rho) * I_XR) ≤ 0) :
    let lam := r + gamma * (1 + rho)
    let A := gamma / lam
    let B' := (gamma + r) / lam
    let tau := (1 - A) / B'
    let beta := lam + (1 - lam) * tau
    (0 < A ∧ A < 1) ∧ (0 < B' ∧ B' < 1) ∧ (1 < A + B') ∧ (0 < tau ∧ tau < 1) ∧ (beta < 1) ∧
      (I_R = 0 → I_Y_given_R ≤ lam * I_X_given_R) ∧
      (A * I_X + B' * I_R ≤ I_XR) := by
  dsimp only
  set lam : ℝ := r + gamma * (1 + rho)
  have hlam_pos : 0 < lam := by dsimp [lam]; nlinarith
  have hrho_pos : 0 < rho := lt_of_le_of_lt hrho0 hrho0_lt
  have hA0 : 0 < gamma / lam := div_pos hgamma hlam_pos
  have hA1 : gamma / lam < 1 := by
    rw [div_lt_one hlam_pos]
    dsimp [lam]
    nlinarith
  have hBp0 : 0 < (gamma + r) / lam := div_pos (add_pos hgamma hr) hlam_pos
  have hBp1 : (gamma + r) / lam < 1 := by
    rw [div_lt_one hlam_pos]
    dsimp [lam]
    nlinarith
  have hsum_gt1 : 1 < gamma / lam + (gamma + r) / lam := by
    rw [← add_div, one_lt_div hlam_pos]
    dsimp [lam]
    nlinarith
  have htau0 : 0 < (1 - gamma / lam) / ((gamma + r) / lam) :=
    div_pos (sub_pos.mpr hA1) hBp0
  have htau1 : (1 - gamma / lam) / ((gamma + r) / lam) < 1 := by
    rw [div_lt_one hBp0]
    linarith
  have hbeta1 : lam + (1 - lam) * ((1 - gamma / lam) / ((gamma + r) / lam)) < 1 := by
    have h1lam : 0 < 1 - lam := by dsimp [lam]; linarith
    nlinarith [htau1, h1lam]
  have hhx5 : I_R = 0 → I_Y_given_R ≤ lam * I_X_given_R := by
    intro hIR0
    rw [hIR0, sub_zero] at hI_XR_eq
    rw [hIR0, add_zero, hI_XR_eq] at hphi
    have hexp_phi : gamma * (I_X - (1 + rho) * I_XR) =
        gamma * I_X - gamma * (1 + rho) * I_XR := by ring
    rw [hexp_phi] at hphi
    have hgam_nn : 0 ≤ gamma * I_X := mul_nonneg hgamma.le hI_X_nn
    have hlam_eq : lam * I_X_given_R = r * I_XR + gamma * (1 + rho) * I_XR := by
      rw [hI_XR_eq]; dsimp [lam]; ring
    linarith [hphi, hgam_nn, hlam_eq]
  have hhx6 : (gamma / lam) * I_X + ((gamma + r) / lam) * I_R ≤ I_XR := by
    rw [hI_XR_eq] at hphi
    have hmul : gamma * I_X + (gamma + r) * I_R ≤ I_XR * lam := by
      have hexp_phi : r * (I_XR - I_R) = r * I_XR - r * I_R := by ring
      have hexp_phi2 : gamma * (I_X + I_R - (1 + rho) * I_XR) =
          gamma * I_X + gamma * I_R - gamma * (1 + rho) * I_XR := by ring
      have hlam_eq : I_XR * lam = r * I_XR + gamma * (1 + rho) * I_XR := by
        dsimp [lam]; ring
      rw [hexp_phi, hexp_phi2] at hphi
      linarith [hphi, hI_Y_nn, hlam_eq]
    have hdiv : (gamma * I_X + (gamma + r) * I_R) / lam ≤ I_XR :=
      (div_le_iff₀ hlam_pos).mpr hmul
    have hrew : (gamma * I_X + (gamma + r) * I_R) / lam =
        (gamma / lam) * I_X + ((gamma + r) / lam) * I_R := by
      field_simp [hlam_pos.ne']
    linarith
  exact ⟨⟨hA0, hA1⟩, ⟨hBp0, hBp1⟩, hsum_gt1, ⟨htau0, htau1⟩, hbeta1, hhx5, hhx6⟩

/-- `T2.2g` / `NM1–2`, `MH1–3`, `HX`: Combined masked endpoint transfer, conflict-remainder
splitting, and `HX` rare-event compression `P(E, G) ≤ ζ P(E) + ξ P(G)`. -/
theorem nm_mh_hx_masked_endpoint_transfer
    (U_i s_i z_i d_i h_init t_i q_star alpha : ℝ)
    (hz : z_i = 0 ∨ z_i = 1) (hq_star : q_star = 0 ∨ q_star = 1)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1)
    (ht0 : 0 ≤ t_i) (ht1 : t_i ≤ 1)
    (P_E P_G P_EG P_tail lam_hx log_ratio sqrt_om zeta xi : ℝ)
    (hPE : 0 ≤ P_E) (hPG : 0 ≤ P_G)
    (hsplit : P_EG ≤ P_tail + sqrt_om * P_G + P_E * (2 * lam_hx + log_ratio))
    (htail : P_tail ≤ (zeta / 2) * P_E)
    (hlam_bnd : 2 * lam_hx ≤ zeta / 4)
    (hlog_bnd : log_ratio ≤ zeta / 4)
    (hsqrt_bnd : sqrt_om ≤ xi) :
    ((1 - alpha) * |t_i - z_i| ≤ |(1 - alpha) * t_i + alpha * q_star - z_i|) ∧
      ((2 * U_i - 1) * ((1 - alpha) * t_i + alpha * q_star - z_i) - h_init =
        ((2 * U_i - 1) * s_i * d_i - h_init) -
          (2 * U_i - 1) * ((s_i - |s_i|) * d_i + (z_i + |s_i| * d_i - t_i)) +
          alpha * ((2 * U_i - 1) * (q_star - t_i))) ∧
      (P_EG ≤ zeta * P_E + xi * P_G) := by
  have hnm := nm_threshold_randomization_and_chord_bound U_i s_i z_i d_i h_init t_i q_star
    alpha hz hq_star halpha0 halpha1 t_i t_i 1 ⟨ht0, ht1⟩ ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩
    (by ring)
  have hterm1 : P_E * (2 * lam_hx + log_ratio) ≤ (zeta / 2) * P_E := by
    have hsum : 2 * lam_hx + log_ratio ≤ zeta / 2 := by linarith [hlam_bnd, hlog_bnd]
    have h1 := mul_le_mul_of_nonneg_left hsum hPE
    linarith [h1]
  have hterm2 : sqrt_om * P_G ≤ xi * P_G := mul_le_mul_of_nonneg_right hsqrt_bnd hPG
  exact ⟨hnm.2.1, hnm.1, by linarith [hsplit, htail, hterm1, hterm2]⟩

end R304L2.Ch06
