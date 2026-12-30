/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch03_HypergraphAndNonAdditivity
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Field

/-!
# UMT-2 Chapter 6: Reconstruction Metrics (`Theorem Metr`) & Prescribed Bandwidth

Formalizes:
1. One-price Hamming control (`one_price_hamming_rate_formula`) and universal `{L, H}` metric
   lower bound below `L` (`one_price_metric_lower_bound`), plus exact integer decidability
   at rational points (`hammingRateFormula_lt_rat_iff`).
2. Metric extension `Theorem Metr` (`metricExtensionTable`, `metric_extension_axioms`,
   `metric_extension_moment_transfer` proving `(21.1)`, `(21.3)`, `(21.4)`).
3. Prescribed-band dichotomy strictly separating §12 (sparse cyclic equal-endpoint metrics at
   `D = 1/4`: `sparse_cyclic_bounded_band_12`, `sparse_cyclic_unbounded_band_12`) vs. §21.2
   (reconstruction metrics at arbitrary interior `0 < D < 1`: `metr_prescribed_band_bounded_21_2`,
   `metr_prescribed_band_unbounded_21_2`).
4. Exact `54 × 54` metric witness (`witness_54x54_metric`) instantiated symbolically from the
   3-letter path-graph base with `S = 4`, `L = 1/2`, `H = 1`, `D = 7/10`, `N = 17`, `|Y| = 3`.
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 1: Shared Convexity, Entropy & Upper-Vector Helpers -/

section Helpers

lemma exp_two_convex_sum {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : IsProbDist w)
    (s : ℝ) :
    (2 : ℝ) ^ (-s * ∑ i : ι, w i * f i) ≤ ∑ i : ι, w i * (2 : ℝ) ^ (-s * f i) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsum_w : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := hw.2
  have hj := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := w) (p := fun i => Real.log 2 * (-s * f i))
    (fun i _ => hw.1 i) hsum_w (fun _ _ => Set.mem_univ _)
  have harg : ∑ i ∈ (Finset.univ : Finset ι), w i • (Real.log 2 * (-s * f i)) =
      Real.log 2 * (-s * ∑ i : ι, w i * f i) := by
    simp only [smul_eq_mul]
    calc
      ∑ i : ι, w i * (Real.log 2 * (-s * f i))
          = ∑ i : ι, (Real.log 2 * -s) * (w i * f i) := by
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (Real.log 2 * -s) * ∑ i : ι, w i * f i := by rw [← Finset.mul_sum]
      _ = Real.log 2 * (-s * ∑ i : ι, w i * f i) := by ring
  have hrhs : ∑ i ∈ (Finset.univ : Finset ι), w i • Real.exp (Real.log 2 * (-s * f i)) =
      ∑ i : ι, w i * (2 : ℝ) ^ (-s * f i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [smul_eq_mul]
    rw [Real.rpow_def_of_pos h2pos]
  rw [harg, hrhs] at hj
  have hlhs : (2 : ℝ) ^ (-s * ∑ i : ι, w i * f i) =
      Real.exp (Real.log 2 * (-s * ∑ i : ι, w i * f i)) := by
    rw [Real.rpow_def_of_pos h2pos, mul_comm]
  rw [hlhs]
  exact hj

lemma rpow_one_sub_le_linear {a t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ^ (1 - t) ≤ (1 - t) * a + t := by
  have hj := convexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (0 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_log ha, mul_one] at hj
  have hlhs : a ^ (1 - t) = Real.exp ((1 - t) * Real.log a) := by
    rw [Real.rpow_def_of_pos ha, mul_comm]
  rw [hlhs]
  exact hj

lemma two_rpow_seg_le (c s S : ℝ) (hs0 : 0 ≤ s) (hsS : s ≤ S) (hS : 0 < S) :
    (2 : ℝ) ^ (c * s) ≤ (1 - s / S) + (s / S) * (2 : ℝ) ^ (c * S) := by
  have ht0 : 0 ≤ s / S := div_nonneg hs0 hS.le
  have ht1 : s / S ≤ 1 := (div_le_one hS).mpr hsS
  have hj := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (c * S * Real.log 2))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hj
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlhs : (2 : ℝ) ^ (c * s) = Real.exp ((s / S) * (c * S * Real.log 2)) := by
    rw [Real.rpow_def_of_pos h2pos]
    congr 1
    field_simp [hS.ne']
  have hrhs : (2 : ℝ) ^ (c * S) = Real.exp (c * S * Real.log 2) := by
    rw [Real.rpow_def_of_pos h2pos (c * S), mul_comm]
  rw [hlhs, hrhs]
  exact hj

lemma isUpperVector_of_jdecoder_bound (T : LossTable) (b : ℕ+) (dec : JDecoder T b.1)
    (l : Word T.X b.1 → ℝ) (hl0 : ∀ u, 0 ≤ l u) (hlb : ∀ u, l u ≤ (b.1 : ℝ))
    (hdec : ∀ u q, (∑ i : Fin b.1, ∑ a : Fin T.A,
      (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ l u) :
    IsUpperVector T b l := by
  refine ⟨hl0, hlb, fun μ hμ => ?_⟩
  let qBest : Fin b.1 → Fin T.Q := fun i =>
    (Finset.univ.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
      (fun q => h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) q)).choose
  have hqBest : ∀ i : Fin b.1,
      g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) =
      h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qBest i) :=
    fun i => (Finset.univ.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
      (fun q => h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
        q)).choose_spec.2
  have hswap : ∀ i : Fin b.1, ∀ a : Fin T.A,
      ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
        (T.c x (qBest i) a : ℝ) =
      ∑ u : Word T.X b.1, μ u * (T.c (u i) (qBest i) a : ℝ) := fun i a => by
    calc
      ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
            (T.c x (qBest i) a : ℝ)
          = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
              if u i = x then μ u * (T.c x (qBest i) a : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun u _ => by by_cases h : u i = x <;> simp [h])
      _ = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
            if u i = x then μ u * (T.c x (qBest i) a : ℝ) else 0 := Finset.sum_comm
      _ = ∑ u : Word T.X b.1, μ u * (T.c (u i) (qBest i) a : ℝ) :=
            Finset.sum_congr rfl (fun u _ => by simp)
  calc
    ∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
        = ∑ i : Fin b.1,
            h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qBest i) :=
          Finset.sum_congr rfl (fun i _ => hqBest i)
    _ ≤ ∑ i : Fin b.1, ∑ a : Fin T.A, (dec qBest i).probs a *
          ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
            (T.c x (qBest i) a : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          calc
            h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qBest i)
                = ∑ a : Fin T.A, (dec qBest i).probs a *
                    h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qBest i) := by
                  rw [← Finset.sum_mul, (dec qBest i).sum_one, one_mul]
            _ ≤ ∑ a : Fin T.A, (dec qBest i).probs a *
                  ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                    (T.c x (qBest i) a : ℝ) :=
                  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                    (Finset.inf'_le _ (Finset.mem_univ a)) ((dec qBest i).nonneg a))
    _ = ∑ u : Word T.X b.1, μ u * ∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec qBest i).probs a * (T.c (u i) (qBest i) a : ℝ) := by
          simp_rw [hswap, Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun i _ =>
            Finset.sum_congr rfl (fun a _ => mul_left_comm _ _ _)))
    _ ≤ ∑ u : Word T.X b.1, μ u * l u :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hdec u qBest) (hμ.1 u))

lemma shannonEntropy_le_one_add_one_sub_max {α : Type*} [Fintype α] [Nonempty α]
    {p : α → ℝ} (hp : IsProbDist p) (x₀ : α) :
    shannonEntropy p ≤ 1 + (1 - p x₀) * log2 (Fintype.card α : ℝ) := by
  classical
  let m : ℝ := p x₀
  have hm0 : 0 ≤ m := hp.1 x₀
  have hm1 : m ≤ 1 := isProbDist_le_one hp x₀
  by_cases hm_eq1 : m = 1
  · have hzero : ∀ x : α, x ≠ x₀ → p x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hne)
      have hsum_ge : p x₀ + p x ≤ ∑ y : α, p y := by
        have hsub : ({x₀, x} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hp.1 y)
        rw [Finset.sum_pair hx.symm] at hle
        exact hle
      linarith [hp.2, hm_eq1]
    have hent0 : shannonEntropy p = 0 := by
      unfold shannonEntropy
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases hx : x = x₀
      · subst hx
        have hx1 : p x = 1 := hm_eq1
        simp [hx1]
      · simp [hzero x hx]
    rw [hent0, show 1 - p x₀ = 0 by linarith, zero_mul, add_zero]
    exact zero_le_one
  · have hm_lt1 : m < 1 := lt_of_le_of_ne hm1 hm_eq1
    have h1mm_pos : 0 < 1 - m := sub_pos.mpr hm_lt1
    let Rest := { x : α // x ≠ x₀ }
    have hrest_ne : Nonempty Rest := by
      by_contra hno
      have h_all : ∀ x : α, x = x₀ := by
        intro x
        by_contra hne
        exact hno ⟨⟨x, hne⟩⟩
      have hsum : ∑ x : α, p x = p x₀ :=
        Finset.sum_eq_single x₀ (fun y _ hy => False.elim (hy (h_all y)))
          (fun h => False.elim (h (Finset.mem_univ x₀)))
      linarith [hp.2]
    let q : Rest → ℝ := fun x => p x.1 / (1 - m)
    have hq_sum_raw : ∑ x : Rest, p x.1 = 1 - m := by
      have hsub : ∑ x : Rest, p x.1 = ∑ x ∈ Finset.univ.erase x₀, p x := by
        rw [← Finset.sum_subtype (Finset.univ.erase x₀) (fun x => by simp)]
      have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ x₀)
      rw [hp.2] at hadd
      linarith
    have hq : IsProbDist q := by
      refine ⟨fun x => div_nonneg (hp.1 x.1) h1mm_pos.le, ?_⟩
      dsimp [q]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hq_sum_raw, ← div_eq_mul_inv, div_self h1mm_pos.ne']
    have hq_ent : shannonEntropy q ≤ log2 (Fintype.card Rest : ℝ) :=
      shannonEntropy_le_log2_card hq
    have hcard_le : (Fintype.card Rest : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (fun x : α => x ≠ x₀)
    have hrest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hlog_le : shannonEntropy q ≤ log2 (Fintype.card α : ℝ) :=
      le_trans hq_ent (log2_le_log2 hrest_pos hcard_le)
    have hsum_rest :
        -(∑ x : Rest, if p x.1 = 0 then 0 else p x.1 * log2 (p x.1)) =
          (1 - m) * shannonEntropy q - (if 1 - m = 0 then 0 else (1 - m) * log2 (1 - m)) := by
      have h1m_ne : 1 - m ≠ 0 := h1mm_pos.ne'
      simp only [h1m_ne, ↓reduceIte]
      unfold shannonEntropy
      have hterm : ∀ x : Rest,
          (1 - m) * (-(if q x = 0 then 0 else q x * log2 (q x))) =
            -(if p x.1 = 0 then 0 else p x.1 * log2 (p x.1)) + p x.1 * log2 (1 - m) := by
        intro x
        by_cases hpx : p x.1 = 0
        · have hqx : q x = 0 := by simp [q, hpx]
          simp [hpx, hqx]
        · have hqx : q x ≠ 0 := div_ne_zero hpx h1m_ne
          have hpx_pos : 0 < p x.1 := lt_of_le_of_ne (hp.1 x.1) (Ne.symm hpx)
          simp only [hqx, hpx, ↓reduceIte]
          dsimp [q]
          rw [log2_div_sub hpx_pos h1mm_pos]
          field [h1m_ne]
      calc
        -(∑ x : Rest, if p x.1 = 0 then 0 else p x.1 * log2 (p x.1))
            = ∑ x : Rest, (-(if p x.1 = 0 then 0 else p x.1 * log2 (p x.1))) := by
              rw [Finset.sum_neg_distrib]
        _ = ∑ x : Rest, ((1 - m) * (-(if q x = 0 then 0 else q x * log2 (q x))) -
              p x.1 * log2 (1 - m)) := Finset.sum_congr rfl (fun x _ => by linarith [hterm x])
        _ = (∑ x : Rest, (1 - m) * (-(if q x = 0 then 0 else q x * log2 (q x)))) -
              ∑ x : Rest, p x.1 * log2 (1 - m) := by rw [Finset.sum_sub_distrib]
        _ = (1 - m) * (-∑ x : Rest, if q x = 0 then 0 else q x * log2 (q x)) -
              (1 - m) * log2 (1 - m) := by
              rw [← Finset.sum_mul, hq_sum_raw]
              congr 1
              simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    have hent_split : shannonEntropy p =
        -(if m = 0 then 0 else m * log2 m) -
          ∑ x : Rest, if p x.1 = 0 then 0 else p x.1 * log2 (p x.1) := by
      unfold shannonEntropy
      rw [← Finset.add_sum_erase Finset.univ
        (fun x : α => if p x = 0 then 0 else p x * log2 (p x)) (Finset.mem_univ x₀)]
      have hsub : ∑ x ∈ Finset.univ.erase x₀, (if p x = 0 then 0 else p x * log2 (p x)) =
          ∑ x : Rest, if p x.1 = 0 then 0 else p x.1 * log2 (p x.1) := by
        exact Finset.sum_subtype (Finset.univ.erase x₀) (p := fun x => x ≠ x₀)
          (fun x => by simp)
          (fun x => if p x = 0 then 0 else p x * log2 (p x))
      rw [hsub]
      dsimp [m]
      ring
    have hbin_eq : binEntropy m =
        -(if m = 0 then 0 else m * log2 m) -
          (if 1 - m = 0 then 0 else (1 - m) * log2 (1 - m)) := by
      unfold binEntropy shannonEntropy
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    have hbin_le1 : binEntropy m ≤ 1 := (binEntropy_bounds ⟨hm0, hm1⟩).2
    have hmul_le : (1 - m) * shannonEntropy q ≤ (1 - m) * log2 (Fintype.card α : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le h1mm_pos.le
    linarith

lemma log2_le_of_pow_le {M : ℕ} (hM : 1 ≤ M) (a b : ℕ) (hb : 0 < b)
    (hpow : M ^ b ≤ 2 ^ a) :
    log2 (M : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hpowR : (M : ℝ) ^ b ≤ (2 : ℝ) ^ a := by exact_mod_cast hpow
  have hlog := log2_le_log2 (pow_pos hMpos b) hpowR
  rw [log2_pow_eq hMpos b, log2_pow_eq (by norm_num) a, log2_two, mul_one] at hlog
  exact (le_div_iff₀ hbpos).mpr (by linarith)

lemma le_log2_of_pow_le {M : ℕ} (a b : ℕ) (hb : 0 < b) (hpow : 2 ^ a ≤ M ^ b) :
    (a : ℝ) / (b : ℝ) ≤ log2 (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have h2 : 0 < 2 ^ a := pow_pos (by decide) a
    have hMb : 0 < M ^ b := lt_of_lt_of_le h2 hpow
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h0 => by simp [h0, hb.ne'] at hMb))
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hpowR : (2 : ℝ) ^ a ≤ (M : ℝ) ^ b := by exact_mod_cast hpow
  have hlog := log2_le_log2 (pow_pos (by norm_num) a) hpowR
  rw [log2_pow_eq hMpos b, log2_pow_eq (by norm_num) a, log2_two, mul_one] at hlog
  exact (div_le_iff₀ hbpos).mpr (by linarith)

end Helpers

/-! ## Section 2: One-Price Hamming Control (§21.1) & `{L, H}` Lower Bound -/

section OnePriceHamming

/-- Closed-form Hamming rate formula `F_M(δ)` for alphabet `M ≥ 2` and normalized budget `δ`. -/
noncomputable def hammingRateFormula (M : ℕ) (δ : ℝ) : ℝ :=
  if δ ≥ 1 - 1 / (M : ℝ) then 0
  else log2 (M : ℝ) - binEntropy δ - δ * log2 ((M : ℝ) - 1)

/-- Symmetric metric loss table with uniform off-diagonal price `p > 0`. -/
def IsOnePriceHamming (T : MetricLossTable) (p : ℚ) : Prop :=
  0 < p ∧ ∀ (x y : Fin T.X) (q : Fin T.Q), x.1 ≠ y.1 →
    T.c x q ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ = p

lemma one_price_hamming_price_le_one (T : MetricLossTable) (hM : 2 ≤ T.X) (p : ℚ)
    (hp : IsOnePriceHamming T p) : p ≤ 1 := by
  let x0 : Fin T.X := ⟨0, by omega⟩
  let y0 : Fin T.X := ⟨1, by omega⟩
  let q0 : Fin T.Q := ⟨0, T.hQ⟩
  have hne : x0.1 ≠ y0.1 := by simp [x0, y0]
  have heq := hp.2 x0 y0 q0 hne
  rw [← heq]
  exact (T.h_bounds x0 q0 _).2

lemma one_price_hamming_V_b (T : MetricLossTable) (hM : 2 ≤ T.X) (p : ℚ)
    (hp : IsOnePriceHamming T p) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    V_b T.toLossTable b s =
      ((1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s * (p : ℝ))) / (T.X : ℝ)) ^ b.1 := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Rat.cast_pos.mpr hp.1
  have hp_le1 : (p : ℝ) ≤ 1 := by exact_mod_cast one_price_hamming_price_le_one T hM p hp
  have hXpos : (0 : ℝ) < (T.X : ℝ) := Nat.cast_pos.mpr T.hX
  let V1 : ℝ := (1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s * (p : ℝ))) / (T.X : ℝ)
  have hV1_nn : 0 ≤ V1 := by
    dsimp [V1]
    have hM1 : (0 : ℝ) ≤ (T.X : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast hM
      linarith
    positivity
  have hc_eval : ∀ (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A),
      (T.c x q a : ℝ) = if x.1 = a.1 then 0 else (p : ℝ) := by
    intro x q a
    let y : Fin T.X := ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
    by_cases hxy : x.1 = a.1
    · simp only [hxy, ↓reduceIte]
      have ha_eq : a = ⟨x.1, Nat.lt_of_lt_of_eq x.2 T.eq_dim.symm⟩ := Fin.ext hxy.symm
      rw [ha_eq]
      exact_mod_cast T.diag_zero x q
    · simp only [hxy, ↓reduceIte]
      have ha_eq : a = ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ := Fin.ext rfl
      rw [ha_eq]
      exact_mod_cast hp.2 x y q hxy
  have h1 : V1 ^ b.1 ≤ V_b T.toLossTable b s := by
    refine le_csInf ⟨_, _, isProbDist_dirac (word_nonempty T.toLossTable b).some, rfl⟩ ?_
    rintro v ⟨P, hP, rfl⟩
    have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T.toLossTable b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩
      rintro w ⟨l, hl, rfl⟩
      calc
        ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u)
            ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
        _ = 1 := by simpa using hP.2
    let l_u : Word T.X b.1 → Word T.X b.1 → ℝ := fun uStar u =>
      ∑ i : Fin b.1, if u i = uStar i then 0 else (p : ℝ)
    have hl_uv : ∀ uStar, IsUpperVector T.toLossTable b (l_u uStar) := by
      intro uStar
      let dec : JDecoder T.toLossTable b.1 := fun _ i =>
        diracSimplex T.hA ⟨(uStar i).1, Nat.lt_of_lt_of_eq (uStar i).2 T.eq_dim.symm⟩
      refine isUpperVector_of_jdecoder_bound T.toLossTable b dec (l_u uStar) ?_ ?_ ?_
      · intro u
        exact Finset.sum_nonneg (fun i _ => by by_cases h : u i = uStar i <;> simp [h, hp_pos.le])
      · intro u
        calc
          l_u uStar u ≤ ∑ _i : Fin b.1, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
            by_cases h : u i = uStar i <;> simp [h, hp_le1])
          _ = (b.1 : ℝ) := by simp
      · intro u q
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hsum_a : ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ) =
            (T.c (u i) (q i)
              ⟨(uStar i).1, Nat.lt_of_lt_of_eq (uStar i).2 T.eq_dim.symm⟩ : ℝ) := by
          simp [dec, diracSimplex]
        rw [hsum_a, hc_eval]
        by_cases h : u i = uStar i
        · simp [h]
        · have h1' : (u i).1 ≠ (uStar i).1 := fun he => h (Fin.ext he)
          simp [h, h1']
    have havg :
        ∑ uStar : Word T.X b.1, ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_u uStar u) =
          (T.X : ℝ) ^ b.1 * V1 ^ b.1 := by
      rw [Finset.sum_comm]
      have hterm : ∀ u : Word T.X b.1,
          ∑ uStar : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_u uStar u) =
            P u * ((T.X : ℝ) ^ b.1 * V1 ^ b.1) := by
        intro u
        rw [← Finset.mul_sum]
        congr 1
        have hprod : ∀ uStar : Word T.X b.1,
            (2 : ℝ) ^ (-s * l_u uStar u) =
              ∏ i : Fin b.1, (if u i = uStar i then (1 : ℝ) else (2 : ℝ) ^ (-s * (p : ℝ))) := by
          intro uStar
          dsimp [l_u]
          rw [Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num)]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          by_cases h : u i = uStar i
          · simp [h]
          · simp [h]
        simp_rw [hprod]
        rw [← Fintype.prod_sum (fun i x =>
          if u i = x then (1 : ℝ) else (2 : ℝ) ^ (-s * (p : ℝ)))]
        have hfac : ∀ i : Fin b.1,
            ∑ x : Fin T.X, (if u i = x then (1 : ℝ) else (2 : ℝ) ^ (-s * (p : ℝ))) =
              (T.X : ℝ) * V1 := by
          intro i
          have hadd : ∀ x : Fin T.X,
              (if u i = x then (1 : ℝ) else (2 : ℝ) ^ (-s * (p : ℝ))) =
                (2 : ℝ) ^ (-s * (p : ℝ)) +
                  (if x = u i then 1 - (2 : ℝ) ^ (-s * (p : ℝ)) else 0) := by
            intro x
            by_cases h : u i = x
            · subst h; simp
            · have h' : x ≠ u i := fun he => h he.symm
              simp [h, h']
          simp_rw [hadd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          dsimp [V1]
          field [hXpos.ne']
        calc
          ∏ i : Fin b.1, ∑ x : Fin T.X,
              (if u i = x then (1 : ℝ) else (2 : ℝ) ^ (-s * (p : ℝ)))
              = ∏ _i : Fin b.1, ((T.X : ℝ) * V1) := Finset.prod_congr rfl (fun i _ => hfac i)
          _ = ((T.X : ℝ) * V1) ^ b.1 := by simp
          _ = (T.X : ℝ) ^ b.1 * V1 ^ b.1 := mul_pow _ _ _
      simp_rw [hterm, ← Finset.sum_mul, hP.2, one_mul]
    have hex : ∃ uStar : Word T.X b.1,
        V1 ^ b.1 ≤ ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_u uStar u) := by
      by_contra hnone
      have hall : ∀ uStar : Word T.X b.1,
          ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_u uStar u) < V1 ^ b.1 :=
        fun uStar => lt_of_not_ge (fun hle => hnone ⟨uStar, hle⟩)
      have hcard_eq : Fintype.card (Word T.X b.1) = T.X ^ b.1 := by
        simp only [Fintype.card_fun, Fintype.card_fin]
      have hsum_lt :
          ∑ uStar : Word T.X b.1, ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_u uStar u) <
            (T.X : ℝ) ^ b.1 * V1 ^ b.1 := by
        calc
          ∑ uStar : Word T.X b.1, ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_u uStar u)
              < ∑ _uStar : Word T.X b.1, V1 ^ b.1 :=
                Finset.sum_lt_sum_of_nonempty ⟨fun _ => ⟨0, T.hX⟩, Finset.mem_univ _⟩
                  (fun uStar _ => hall uStar)
          _ = (T.X : ℝ) ^ b.1 * V1 ^ b.1 := by
                rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul, Nat.cast_pow]
      linarith
    obtain ⟨uStar, huStar⟩ := hex
    exact le_trans huStar (le_csSup hbdd ⟨l_u uStar, hl_uv uStar, rfl⟩)
  have h2 : V_b T.toLossTable b s ≤ V1 ^ b.1 := by
    let P_unif : Word T.X b.1 → ℝ := fun _ => ((T.X : ℝ) ^ b.1)⁻¹
    have hP_unif : IsProbDist P_unif := by
      refine ⟨fun _ => inv_nonneg.mpr (pow_nonneg hXpos.le _), ?_⟩
      have hcard_eq : Fintype.card (Word T.X b.1) = T.X ^ b.1 := by
        simp only [Fintype.card_fun, Fintype.card_fin]
      rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul, Nat.cast_pow]
      exact mul_inv_cancel₀ (pow_pos hXpos _).ne'
    have hbdd_outer : BddBelow { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
        v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T.toLossTable b l ∧
          w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } } := by
      refine ⟨0, ?_⟩
      rintro v ⟨P, hP, rfl⟩
      exact le_trans (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))
        (le_csSup ⟨1, by
          rintro w ⟨l, hl, rfl⟩
          calc
            ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
            _ = 1 := by simpa using hP.2⟩
          ⟨fun _ => (b.1 : ℝ), const_upperVector T.toLossTable b, rfl⟩)
    refine le_trans (csInf_le hbdd_outer ⟨P_unif, hP_unif, rfl⟩) ?_
    refine csSup_le ⟨_, fun _ => (b.1 : ℝ), const_upperVector T.toLossTable b, rfl⟩ ?_
    rintro w ⟨l, hl, rfl⟩
    obtain ⟨_, _, dec, hdec⟩ := (upperVector_duality T.toLossTable b l).mp hl
    let q0 : Fin b.1 → Fin T.Q := fun _ => ⟨0, T.hQ⟩
    let α : Fin b.1 → Fin T.X → ℝ :=
      fun i x => (dec q0 i).probs ⟨x.1, Nat.lt_of_lt_of_eq x.2 T.eq_dim.symm⟩
    have hα_dist : ∀ i : Fin b.1, IsProbDist (α i) := by
      intro i
      refine ⟨fun x => (dec q0 i).nonneg _, ?_⟩
      let eAX : Fin T.A ≃ Fin T.X :=
        { toFun := fun a => ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
          invFun := fun x => ⟨x.1, Nat.lt_of_lt_of_eq x.2 T.eq_dim.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eAX]
      exact (dec q0 i).sum_one
    have hl_lb : ∀ u : Word T.X b.1, ∑ i : Fin b.1, (p : ℝ) * (1 - α i (u i)) ≤ l u := by
      intro u
      have hdu := hdec u q0
      have heq_coord : ∀ i : Fin b.1,
          ∑ a : Fin T.A, (dec q0 i).probs a * (T.c (u i) (q0 i) a : ℝ) =
            (p : ℝ) * (1 - α i (u i)) := by
        intro i
        let eAX : Fin T.A ≃ Fin T.X :=
          { toFun := fun a => ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
            invFun := fun x => ⟨x.1, Nat.lt_of_lt_of_eq x.2 T.eq_dim.symm⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eAX.symm]
        have hsum_x : ∑ x : Fin T.X, (dec q0 i).probs (eAX.symm x) *
            (T.c (u i) (q0 i) (eAX.symm x) : ℝ) =
            ∑ x : Fin T.X, (if x = u i then 0 else α i x * (p : ℝ)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hc_eval]
          change α i x * (if (u i).1 = x.1 then (0 : ℝ) else (p : ℝ)) = _
          by_cases hx : x = u i
          · have hx' : (u i).1 = x.1 := congrArg Fin.val hx.symm
            simp [hx, hx']
          · have hx' : (u i).1 ≠ x.1 := fun he => hx (Fin.ext he.symm)
            simp [hx, hx']
        rw [hsum_x]
        have hsplit : ∑ x : Fin T.X, (if x = u i then (0 : ℝ) else α i x * (p : ℝ)) =
            (p : ℝ) * (∑ x : Fin T.X, if x = u i then 0 else α i x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => by by_cases hx : x = u i <;> simp [hx, mul_comm])
        have hind : ∑ x : Fin T.X, (if x = u i then (0 : ℝ) else α i x) = 1 - α i (u i) := by
          have hadd : ∑ x : Fin T.X, ((if x = u i then (0 : ℝ) else α i x) +
              (if x = u i then α i x else 0)) = ∑ x : Fin T.X, α i x :=
            Finset.sum_congr rfl (fun x _ => by by_cases hx : x = u i <;> simp [hx])
          rw [Finset.sum_add_distrib, (hα_dist i).2] at hadd
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hadd
          linarith
        rw [hsplit, hind]
      calc
        ∑ i : Fin b.1, (p : ℝ) * (1 - α i (u i))
            = ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q0 i).probs a * (T.c (u i) (q0 i) a : ℝ) :=
              Finset.sum_congr rfl (fun i _ => (heq_coord i).symm)
        _ ≤ l u := hdu
    have hsum_le : ∑ u : Word T.X b.1, P_unif u * (2 : ℝ) ^ (-s * l u) ≤
        ∏ i : Fin b.1, ((T.X : ℝ)⁻¹ * ∑ x : Fin T.X, (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x))) := by
      have hterm_le : ∀ u : Word T.X b.1,
          P_unif u * (2 : ℝ) ^ (-s * l u) ≤
            ∏ i : Fin b.1, (T.X : ℝ)⁻¹ * (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i (u i))) := by
        intro u
        have hP_prod : P_unif u = ∏ _i : Fin b.1, (T.X : ℝ)⁻¹ := by
          dsimp [P_unif]
          rw [Finset.prod_const, Finset.card_fin, ← inv_pow]
        have hexp_le : (2 : ℝ) ^ (-s * l u) ≤
            ∏ i : Fin b.1, (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i (u i))) := by
          have hpow_le : (2 : ℝ) ^ (-s * l u) ≤
              (2 : ℝ) ^ (-s * ∑ i : Fin b.1, (p : ℝ) * (1 - α i (u i))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonpos_left (hl_lb u)
              (neg_nonpos.mpr hs))
          refine le_trans hpow_le ?_
          rw [Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num)]
          refine le_of_eq (Finset.prod_congr rfl (fun i _ => by congr 1; ring))
        rw [hP_prod, Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left hexp_le (Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr
          hXpos.le))
      calc
        ∑ u : Word T.X b.1, P_unif u * (2 : ℝ) ^ (-s * l u)
            ≤ ∑ u : Word T.X b.1,
                ∏ i : Fin b.1, (T.X : ℝ)⁻¹ * (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i (u i))) :=
              Finset.sum_le_sum (fun u _ => hterm_le u)
        _ = ∏ i : Fin b.1, ∑ x : Fin T.X,
              (T.X : ℝ)⁻¹ * (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x)) :=
            (Fintype.prod_sum (fun i x =>
              (T.X : ℝ)⁻¹ * (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x)))).symm
        _ = ∏ i : Fin b.1, ((T.X : ℝ)⁻¹ * ∑ x : Fin T.X,
              (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x))) :=
            Finset.prod_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    have hfac_le : ∀ i : Fin b.1,
        (T.X : ℝ)⁻¹ * ∑ x : Fin T.X, (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x)) ≤ V1 := by
      intro i
      let a0 : ℝ := (2 : ℝ) ^ (-s * (p : ℝ))
      have ha0_pos : 0 < a0 := Real.rpow_pos_of_pos (by norm_num) _
      have hterm : ∀ x : Fin T.X,
          (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x)) ≤ (1 - α i x) * a0 + α i x := by
        intro x
        have hmul : (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x)) = a0 ^ (1 - α i x) := by
          dsimp [a0]
          rw [← Real.rpow_mul (by norm_num)]
        rw [hmul]
        exact rpow_one_sub_le_linear ha0_pos ((hα_dist i).1 x) (isProbDist_le_one (hα_dist i) x)
      have hsum_x : ∑ x : Fin T.X, (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x)) ≤
          1 + ((T.X : ℝ) - 1) * a0 := by
        calc
          ∑ x : Fin T.X, (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x))
              ≤ ∑ x : Fin T.X, ((1 - α i x) * a0 + α i x) :=
                Finset.sum_le_sum (fun x _ => hterm x)
          _ = (∑ x : Fin T.X, (a0 - a0 * α i x)) + ∑ x : Fin T.X, α i x := by
                rw [Finset.sum_add_distrib]
                congr 1
                exact Finset.sum_congr rfl (fun x _ => by ring)
          _ = ((T.X : ℝ) * a0 - a0 * ∑ x : Fin T.X, α i x) + 1 := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
                  nsmul_eq_mul, ← Finset.mul_sum, (hα_dist i).2]
          _ = 1 + ((T.X : ℝ) - 1) * a0 := by rw [(hα_dist i).2]; ring
      calc
        (T.X : ℝ)⁻¹ * ∑ x : Fin T.X, (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x))
            ≤ (T.X : ℝ)⁻¹ * (1 + ((T.X : ℝ) - 1) * a0) :=
              mul_le_mul_of_nonneg_left hsum_x (inv_nonneg.mpr hXpos.le)
        _ = V1 := by dsimp [V1, a0]; rw [inv_mul_eq_div]
    calc
      ∑ u : Word T.X b.1, P_unif u * (2 : ℝ) ^ (-s * l u)
          ≤ ∏ i : Fin b.1, ((T.X : ℝ)⁻¹ * ∑ x : Fin T.X,
              (2 : ℝ) ^ (-s * (p : ℝ) * (1 - α i x))) := hsum_le
      _ ≤ ∏ _i : Fin b.1, V1 := Finset.prod_le_prod₀ (fun i _ =>
            mul_nonneg (inv_nonneg.mpr hXpos.le) (Finset.sum_nonneg (fun x _ =>
              Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))) (fun i _ => hfac_le i)
      _ = V1 ^ b.1 := by simp
  exact le_antisymm h2 h1

lemma hamming_sup_legendre_eq (M : ℕ) (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    sSup { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧
      v = -log2 ((1 + ((M : ℝ) - 1) * (2 : ℝ) ^ (-s')) / (M : ℝ)) - s' * δ } =
      hammingRateFormula M δ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  let V_H : ℝ → ℝ := fun s' => (1 + ((M : ℝ) - 1) * (2 : ℝ) ^ (-s')) / (M : ℝ)
  have hVH_pos : ∀ s' : ℝ, 0 < V_H s' := fun s' => by
    dsimp [V_H]
    positivity
  have hbin_one_sub : binEntropy (1 - 1 / (M : ℝ)) =
      log2 (M : ℝ) - (1 - 1 / (M : ℝ)) * log2 ((M : ℝ) - 1) := by
    unfold binEntropy shannonEntropy
    rw [Fintype.sum_bool]
    have h1 : 1 - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by
      field_simp [hMpos.ne']
    have h2 : 1 - (1 - 1 / (M : ℝ)) = 1 / (M : ℝ) := by ring
    have hne1 : ((M : ℝ) - 1) / (M : ℝ) ≠ 0 := (div_pos hM1_pos hMpos).ne'
    have hne2 : (1 / (M : ℝ)) ≠ 0 := (div_pos zero_lt_one hMpos).ne'
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h2, h1]
    simp only [hne1, hne2, ↓reduceIte]
    rw [log2_div_sub hM1_pos hMpos, log2_div_sub zero_lt_one hMpos, log2_one, zero_sub]
    have heq : (1 / (M : ℝ)) * log2 (M : ℝ) + ((M : ℝ) - 1) / (M : ℝ) * log2 (M : ℝ) =
        log2 (M : ℝ) := by
      field [hMpos.ne']
    linarith
  have hub : ∀ s' : ℝ, 0 ≤ s' → -log2 (V_H s') - s' * δ ≤ hammingRateFormula M δ := by
    intro s' hs'
    let x : ℝ := ((M : ℝ) - 1) * (2 : ℝ) ^ (-s')
    have hx_pos : 0 < x := mul_pos hM1_pos (Real.rpow_pos_of_pos (by norm_num) _)
    have hx1_pos : 0 < 1 + x := by linarith
    have hlogVH : log2 (V_H s') = log2 (1 + x) - log2 (M : ℝ) := by
      dsimp [V_H, x]
      exact log2_div_sub hx1_pos hMpos
    have hs'_eq : s' = log2 ((M : ℝ) - 1) - log2 x := by
      dsimp [x]
      rw [log2_mul_add hM1_pos (Real.rpow_pos_of_pos (by norm_num) _), log2_two_rpow]
      ring
    by_cases hδ_ge : 1 - 1 / (M : ℝ) ≤ δ
    · have h1m_bounds : 0 ≤ 1 - 1 / (M : ℝ) ∧ 1 - 1 / (M : ℝ) ≤ 1 := by
        have hinv1 : 1 / (M : ℝ) ≤ 1 :=
          (div_le_one hMpos).mpr (by exact_mod_cast (by omega : 1 ≤ M))
        have hinv0 : 0 ≤ 1 / (M : ℝ) := div_nonneg zero_le_one hMpos.le
        exact ⟨by linarith, by linarith⟩
      let p : Bool → ℝ := fun b => if b then 1 - 1 / (M : ℝ) else 1 / (M : ℝ)
      let q : Bool → ℝ := fun b => if b then x / (1 + x) else 1 / (1 + x)
      have hp : IsProbDist p := by
        have hp0 := binEntropy_isProbDist h1m_bounds
        refine ⟨fun b => by cases b <;> dsimp [p] <;> linarith [h1m_bounds.1, h1m_bounds.2], ?_⟩
        rw [Fintype.sum_bool]
        dsimp [p]
        ring
      have hq_nn : ∀ b : Bool, 0 ≤ q b := fun b => by cases b <;> dsimp [q] <;> positivity
      have hq_pos : ∀ b : Bool, 0 < q b := fun b => by cases b <;> dsimp [q] <;> positivity
      have hq_sum : ∑ b : Bool, q b = 1 := by
        rw [Fintype.sum_bool]; dsimp [q]; field [hx1_pos.ne']
      have hkl : 0 ≤ klDiv p q := klDiv_nonneg hp ⟨hq_nn, hq_sum⟩ (fun b _ => hq_pos b)
      have hkl_eq : klDiv p q =
          -binEntropy (1 - 1 / (M : ℝ)) - (1 - 1 / (M : ℝ)) * log2 x + log2 (1 + x) := by
        unfold klDiv binEntropy shannonEntropy
        rw [Fintype.sum_bool, Fintype.sum_bool]
        have hpt_pos : 0 < 1 - 1 / (M : ℝ) := by
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          rw [sub_pos, div_lt_one hMpos]; linarith
        have hpf_pos : 0 < 1 / (M : ℝ) := div_pos zero_lt_one hMpos
        have ht1 : (if p true = 0 then (0 : ℝ) else p true * log2 (p true / q true)) =
            (if (1 - 1 / (M : ℝ)) = 0 then 0 else (1 - 1 / (M : ℝ)) * log2 (1 - 1 / (M : ℝ))) -
              (1 - 1 / (M : ℝ)) * log2 x + (1 - 1 / (M : ℝ)) * log2 (1 + x) := by
          have hpt : p true = 1 - 1 / (M : ℝ) := rfl
          have hqt : q true = x / (1 + x) := rfl
          rw [hpt, hqt]
          simp only [hpt_pos.ne', ↓reduceIte]
          have hdiv : (1 - 1 / (M : ℝ)) / (x / (1 + x)) = (1 - 1 / (M : ℝ)) * (1 + x) / x := by
            field_simp [hx_pos.ne', hx1_pos.ne']
          rw [hdiv, log2_div_sub (mul_pos hpt_pos hx1_pos) hx_pos,
            log2_mul_add hpt_pos hx1_pos]
          ring
        have hf1 : (if p false = 0 then (0 : ℝ) else p false * log2 (p false / q false)) =
            (if (1 - (1 - 1 / (M : ℝ))) = 0 then 0 else
              (1 - (1 - 1 / (M : ℝ))) * log2 (1 - (1 - 1 / (M : ℝ)))) +
              (1 / (M : ℝ)) * log2 (1 + x) := by
          have hpf : p false = 1 / (M : ℝ) := rfl
          have hqf : q false = 1 / (1 + x) := rfl
          have h1m_eq : 1 - (1 - 1 / (M : ℝ)) = 1 / (M : ℝ) := by ring
          rw [hpf, hqf, h1m_eq]
          simp only [hpf_pos.ne', ↓reduceIte]
          have hdiv : (1 / (M : ℝ)) / (1 / (1 + x)) = (1 / (M : ℝ)) * (1 + x) := by
            field_simp [hx1_pos.ne']
          rw [hdiv, log2_mul_add hpf_pos hx1_pos]
          ring
        have hfalse_eq : (if (fun b => if b = true then 1 - 1 / (M : ℝ) else
            1 - (1 - 1 / (M : ℝ))) false = 0 then 0 else
              (fun b => if b = true then 1 - 1 / (M : ℝ) else
                1 - (1 - 1 / (M : ℝ))) false * log2 ((fun b => if b = true then
                  1 - 1 / (M : ℝ) else 1 - (1 - 1 / (M : ℝ))) false)) =
            (if 1 - (1 - 1 / (M : ℝ)) = 0 then 0 else
              (1 - (1 - 1 / (M : ℝ))) * log2 (1 - (1 - 1 / (M : ℝ)))) := by
          simp only [Bool.false_eq_true, ↓reduceIte]
        have htrue_eq : (if (fun b => if b = true then 1 - 1 / (M : ℝ) else
            1 - (1 - 1 / (M : ℝ))) true = 0 then 0 else
              (fun b => if b = true then 1 - 1 / (M : ℝ) else
                1 - (1 - 1 / (M : ℝ))) true * log2 ((fun b => if b = true then
                  1 - 1 / (M : ℝ) else 1 - (1 - 1 / (M : ℝ))) true)) =
            (if (1 - 1 / (M : ℝ)) = 0 then 0 else
              (1 - 1 / (M : ℝ)) * log2 (1 - 1 / (M : ℝ))) := by
          simp only [↓reduceIte]
        rw [ht1, hf1, hfalse_eq, htrue_eq]
        ring
      have hrate_le0 : -log2 (V_H s') - s' * (1 - 1 / (M : ℝ)) ≤ 0 := by
        rw [hlogVH, hs'_eq, hbin_one_sub] at *
        linarith
      have hmul : s' * (1 - 1 / (M : ℝ)) ≤ s' * δ := mul_le_mul_of_nonneg_left hδ_ge hs'
      dsimp [hammingRateFormula]
      simp only [hδ_ge, ↓reduceIte]
      linarith
    · have hδ_lt : δ < 1 - 1 / (M : ℝ) := not_le.mp hδ_ge
      have hδ_lt1 : δ < 1 := by
        have : 0 < 1 / (M : ℝ) := div_pos zero_lt_one hMpos
        linarith
      dsimp [hammingRateFormula]
      simp only [hδ_ge, ↓reduceIte]
      by_cases hδ_zero : δ = 0
      · subst hδ_zero
        have hbin0 : binEntropy 0 = 0 := by
          unfold binEntropy shannonEntropy
          rw [Fintype.sum_bool]
          simp
        have hlog1x : 0 ≤ log2 (1 + x) := log2_nonneg (by linarith)
        rw [hlogVH, hbin0]
        linarith
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
        let p : Bool → ℝ := fun b => if b then δ else 1 - δ
        let q : Bool → ℝ := fun b => if b then x / (1 + x) else 1 / (1 + x)
        have hp : IsProbDist p := binEntropy_isProbDist ⟨hδ0, hδ_lt1.le⟩
        have hq_nn : ∀ b : Bool, 0 ≤ q b := fun b => by cases b <;> dsimp [q] <;> positivity
        have hq_pos : ∀ b : Bool, 0 < q b := fun b => by cases b <;> dsimp [q] <;> positivity
        have hq_sum : ∑ b : Bool, q b = 1 := by
          rw [Fintype.sum_bool]; dsimp [q]; field [hx1_pos.ne']
        have hkl : 0 ≤ klDiv p q := klDiv_nonneg hp ⟨hq_nn, hq_sum⟩ (fun b _ => hq_pos b)
        have hkl_eq : klDiv p q = -binEntropy δ - δ * log2 x + log2 (1 + x) := by
          unfold klDiv binEntropy shannonEntropy
          rw [Fintype.sum_bool, Fintype.sum_bool]
          have h1d_pos : 0 < 1 - δ := by linarith
          have ht1 : (if p true = 0 then (0 : ℝ) else p true * log2 (p true / q true)) =
              (if p true = 0 then 0 else p true * log2 (p true)) - δ * log2 x +
                δ * log2 (1 + x) := by
            have hpt : p true = δ := rfl
            have hqt : q true = x / (1 + x) := rfl
            rw [hpt, hqt]
            simp only [hδ_pos.ne', ↓reduceIte]
            have hdiv : δ / (x / (1 + x)) = δ * (1 + x) / x := by
              field_simp [hx_pos.ne', hx1_pos.ne']
            rw [hdiv, log2_div_sub (mul_pos hδ_pos hx1_pos) hx_pos, log2_mul_add hδ_pos hx1_pos]
            ring
          have hf1 : (if p false = 0 then (0 : ℝ) else p false * log2 (p false / q false)) =
              (if p false = 0 then 0 else p false * log2 (p false)) + (1 - δ) * log2 (1 + x) := by
            have hpf : p false = 1 - δ := rfl
            have hqf : q false = 1 / (1 + x) := rfl
            rw [hpf, hqf]
            simp only [h1d_pos.ne', ↓reduceIte]
            have hdiv : (1 - δ) / (1 / (1 + x)) = (1 - δ) * (1 + x) := by
              field_simp [hx1_pos.ne']
            rw [hdiv, log2_mul_add h1d_pos hx1_pos]
            ring
          rw [ht1, hf1]
          ring
        rw [hlogVH, hs'_eq]
        linarith
  have hne : { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧
      v = -log2 (V_H s') - s' * δ }.Nonempty :=
    ⟨-log2 (V_H 0) - 0 * δ, 0, le_rfl, rfl⟩
  have hbdd : BddAbove { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_H s') - s' * δ } :=
    ⟨hammingRateFormula M δ, by rintro v ⟨s', hs', rfl⟩; exact hub s' hs'⟩
  refine le_antisymm (csSup_le hne (by rintro v ⟨s', hs', rfl⟩; exact hub s' hs')) ?_
  by_cases hδ_ge : 1 - 1 / (M : ℝ) ≤ δ
  · dsimp [hammingRateFormula]
    simp only [hδ_ge, ↓reduceIte]
    have hVH0 : V_H 0 = 1 := by
      dsimp [V_H]
      simp only [neg_zero, Real.rpow_zero, mul_one]
      field [hMpos.ne']
    have h0 : -log2 (V_H 0) - 0 * δ = 0 := by rw [hVH0, log2_one]; ring
    exact le_trans (le_of_eq h0.symm) (le_csSup hbdd ⟨0, le_rfl, rfl⟩)
  · have hδ_lt : δ < 1 - 1 / (M : ℝ) := not_le.mp hδ_ge
    have hδ_lt1 : δ < 1 := by
      have : 0 < 1 / (M : ℝ) := div_pos zero_lt_one hMpos
      linarith
    dsimp [hammingRateFormula]
    simp only [hδ_ge, ↓reduceIte]
    by_cases hδ_zero : δ = 0
    · subst hδ_zero
      have hbin0 : binEntropy 0 = 0 := by
        unfold binEntropy shannonEntropy
        rw [Fintype.sum_bool]
        simp
      rw [hbin0]
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      let x : ℝ := (2 : ℝ) ^ ε - 1
      have hx_pos : 0 < x := by
        dsimp [x]
        linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε]
      let s' : ℝ := max 0 (log2 (((M : ℝ) - 1) / x))
      have hs'_nn : 0 ≤ s' := le_max_left _ _
      have h2s_ge : ((M : ℝ) - 1) / x ≤ (2 : ℝ) ^ s' := by
        calc
          ((M : ℝ) - 1) / x = (2 : ℝ) ^ log2 (((M : ℝ) - 1) / x) :=
            (two_rpow_eq_of_log2_aux (div_pos hM1_pos hx_pos)).symm
          _ ≤ (2 : ℝ) ^ s' := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
      have hrx_le : ((M : ℝ) - 1) * (2 : ℝ) ^ (-s') ≤ x := by
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
          div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        have h1 := (div_le_iff₀ hx_pos).mp h2s_ge
        linarith
      have hVH_ub : V_H s' ≤ (1 + x) / (M : ℝ) := by
        dsimp [V_H]
        exact div_le_div_of_nonneg_right (by linarith) hMpos.le
      have hlog := log2_le_log2 (hVH_pos s') hVH_ub
      have hlog_lhs : log2 (V_H s') =
          log2 (1 + ((M : ℝ) - 1) * (2 : ℝ) ^ (-s')) - log2 (M : ℝ) := by
        dsimp [V_H]
        exact log2_div_sub (by positivity) hMpos
      have hlog_rhs : log2 ((1 + x) / (M : ℝ)) = log2 (1 + x) - log2 (M : ℝ) :=
        log2_div_sub (add_pos zero_lt_one hx_pos) hMpos
      have h1x_eq : 1 + x = (2 : ℝ) ^ ε := by dsimp [x]; ring
      rw [hlog_lhs, hlog_rhs, h1x_eq, log2_two_rpow] at hlog
      have hmem := le_csSup hbdd ⟨s', hs'_nn, rfl⟩
      linarith
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
      let x : ℝ := δ / (1 - δ)
      have hx_pos : 0 < x := div_pos hδ_pos (by linarith)
      have hx_lt_M1 : x < (M : ℝ) - 1 := by
        dsimp [x]
        rw [div_lt_iff₀ (by linarith : 0 < 1 - δ)]
        have h1 : δ * (M : ℝ) < (M : ℝ) - 1 := by
          have h2 : δ < ((M : ℝ) - 1) / (M : ℝ) := by
            have heq : 1 - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by
              field_simp [hMpos.ne']
            linarith
          exact (lt_div_iff₀ hMpos).mp h2
        linarith
      let s' : ℝ := log2 (((M : ℝ) - 1) / x)
      have hs'_nn : 0 ≤ s' := log2_nonneg ((one_le_div hx_pos).mpr hx_lt_M1.le)
      have h2s : (2 : ℝ) ^ s' = ((M : ℝ) - 1) / x :=
        two_rpow_eq_of_log2_aux (div_pos hM1_pos hx_pos)
      have hVH_eq : V_H s' = (1 + x) / (M : ℝ) := by
        dsimp [V_H]
        have hmul : ((M : ℝ) - 1) * (x / ((M : ℝ) - 1)) = x := mul_div_cancel₀ x hM1_pos.ne'
        rw [Real.rpow_neg (by norm_num), h2s, inv_div, hmul]
      have hbin_eq : binEntropy δ = log2 (1 + x) - δ * log2 x := by
        unfold binEntropy shannonEntropy
        rw [Fintype.sum_bool]
        have h1d_pos : 0 < 1 - δ := by linarith
        have hx1_eq : 1 + x = 1 / (1 - δ) := by dsimp [x]; field [h1d_pos.ne']
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        have h1d_ne : 1 - δ ≠ 0 := h1d_pos.ne'
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hif1 : (if δ = 0 then (0 : ℝ) else δ * log2 δ) = δ * log2 δ := by
          simp only [hδ_ne, ↓reduceIte]
        have hif2 : (if 1 - δ = 0 then (0 : ℝ) else (1 - δ) * log2 (1 - δ)) =
            (1 - δ) * log2 (1 - δ) := by
          simp only [h1d_ne, ↓reduceIte]
        rw [hif1, hif2]
        rw [hx1_eq, one_div, log2_inv_aux h1d_pos]
        have hlogx : log2 x = log2 δ - log2 (1 - δ) := log2_div_sub hδ_pos h1d_pos
        rw [hlogx]
        ring
      have hval : -log2 (V_H s') - s' * δ =
          log2 (M : ℝ) - binEntropy δ - δ * log2 ((M : ℝ) - 1) := by
        rw [hVH_eq, log2_div_sub (by linarith) hMpos]
        have hs'_eq : s' = log2 ((M : ℝ) - 1) - log2 x := log2_div_sub hM1_pos hx_pos
        rw [hs'_eq, hbin_eq]
        ring
      rw [← hval]
      exact le_csSup hbdd ⟨s', hs'_nn, rfl⟩
where
  two_rpow_eq_of_log2_aux {y : ℝ} (hy : 0 < y) : (2 : ℝ) ^ log2 y = y := by
    unfold log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ log_two_pos.ne']
    exact Real.exp_log hy
  log2_inv_aux {y : ℝ} (hy : 0 < y) : log2 y⁻¹ = -log2 y := by
    unfold log2
    rw [Real.log_inv]
    ring

/-- One-price Hamming control (§21.1): `R_J = R_C = R_L = R_b / b = F_M(D / p)`. -/
theorem one_price_hamming_rate_formula (T : MetricLossTable) (hM : 2 ≤ T.X) (p : ℚ)
    (hp : IsOnePriceHamming T p) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    R_J T.toLossTable D hD0 = R_C T.toLossTable D hD0 ∧
    R_C T.toLossTable D hD0 = R_L T.toLossTable D hD0 ∧
    (∀ b : ℕ+, R_b T.toLossTable b D / (b.1 : ℝ) =
      hammingRateFormula T.X ((D : ℝ) / (p : ℝ))) ∧
    R_J T.toLossTable D hD0 = hammingRateFormula T.X ((D : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Rat.cast_pos.mpr hp.1
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Rat.cast_nonneg.mpr hD0
  have hδ_nn : 0 ≤ (D : ℝ) / (p : ℝ) := div_nonneg hD_nn hp_pos.le
  have hRb_eq : ∀ b : ℕ+,
      R_b T.toLossTable b D / (b.1 : ℝ) = hammingRateFormula T.X ((D : ℝ) / (p : ℝ)) := by
    intro b
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    let V_H : ℝ → ℝ := fun s' => (1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s')) / (T.X : ℝ)
    have hVH_pos : ∀ s' : ℝ, 0 < V_H s' := fun s' => by
      dsimp [V_H]
      have : (2 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast hM
      have hTX1 : 0 ≤ (T.X : ℝ) - 1 := by linarith
      positivity
    have hset :
        { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧
          v = C_b T.toLossTable b s - s * (b.1 : ℝ) * (D : ℝ) } =
        (fun y => (b.1 : ℝ) * y) ''
          { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧
            v = -log2 (V_H s') - s' * ((D : ℝ) / (p : ℝ)) } := by
      ext v
      simp only [Set.mem_ofPred, Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨-log2 (V_H (s * (p : ℝ))) - (s * (p : ℝ)) * ((D : ℝ) / (p : ℝ)),
          ⟨s * (p : ℝ), mul_nonneg hs hp_pos.le, rfl⟩, ?_⟩
        unfold C_b
        rw [one_price_hamming_V_b T hM p hp b hs]
        have heq_VH : (1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s * (p : ℝ))) / (T.X : ℝ) =
            V_H (s * (p : ℝ)) := by
          dsimp [V_H]
          ring_nf
        rw [heq_VH, log2_pow_eq (hVH_pos _)]
        field [hp_pos.ne']
      · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
        refine ⟨s' / (p : ℝ), div_nonneg hs' hp_pos.le, ?_⟩
        unfold C_b
        rw [one_price_hamming_V_b T hM p hp b (div_nonneg hs' hp_pos.le)]
        have heq_VH : (1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-(s' / (p : ℝ)) * (p : ℝ))) /
            (T.X : ℝ) = V_H s' := by
          dsimp [V_H]
          have : -(s' / (p : ℝ)) * (p : ℝ) = -s' := by field_simp [hp_pos.ne']
          rw [this]
        rw [heq_VH, log2_pow_eq (hVH_pos _)]
        field [hp_pos.ne']
    have hRb_val : R_b T.toLossTable b D =
        (b.1 : ℝ) * hammingRateFormula T.X ((D : ℝ) / (p : ℝ)) := by
      unfold R_b
      rw [hset]
      have hne : { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧
          v = -log2 (V_H s') - s' * ((D : ℝ) / (p : ℝ)) }.Nonempty :=
        ⟨-log2 (V_H 0) - 0 * ((D : ℝ) / (p : ℝ)), 0, le_rfl, rfl⟩
      have hbdd : BddAbove { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧
          v = -log2 (V_H s') - s' * ((D : ℝ) / (p : ℝ)) } := by
        refine ⟨log2 (T.X : ℝ), ?_⟩
        rintro v ⟨s', hs', rfl⟩
        have h1x : 1 ≤ 1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s') := by
          have : (2 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast hM
          have hTX1 : 0 ≤ (T.X : ℝ) - 1 := by linarith
          have : 0 ≤ ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s') :=
            mul_nonneg hTX1 (Real.rpow_nonneg (by norm_num) _)
          linarith
        have hlog1x : 0 ≤ log2 (1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s')) := log2_nonneg h1x
        have hXpos : (0 : ℝ) < (T.X : ℝ) := Nat.cast_pos.mpr T.hX
        have hlogVH : log2 (V_H s') =
            log2 (1 + ((T.X : ℝ) - 1) * (2 : ℝ) ^ (-s')) - log2 (T.X : ℝ) := by
          dsimp [V_H]
          exact log2_div_sub (by linarith) hXpos
        have hsD : 0 ≤ s' * ((D : ℝ) / (p : ℝ)) := mul_nonneg hs' hδ_nn
        linarith
      have hS_eq : sSup ((fun y : ℝ => (b.1 : ℝ) * y) ''
          { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_H s') - s' * ((D : ℝ) / (p : ℝ)) }) =
          (b.1 : ℝ) * sSup { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧
            v = -log2 (V_H s') - s' * ((D : ℝ) / (p : ℝ)) } := by
        have hbdd_img : BddAbove ((fun y : ℝ => (b.1 : ℝ) * y) ''
            { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧
              v = -log2 (V_H s') - s' * ((D : ℝ) / (p : ℝ)) }) := by
          obtain ⟨M0, hM0⟩ := hbdd
          exact ⟨(b.1 : ℝ) * M0,
            by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM0 hy) hb_pos.le⟩
        refine le_antisymm ?_ ?_
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hb_pos.le
        · rw [← le_div_iff₀' hb_pos]
          refine csSup_le hne (fun y hy => ?_)
          rw [le_div_iff₀' hb_pos]
          exact le_csSup hbdd_img ⟨y, hy, rfl⟩
      rw [hS_eq, hamming_sup_legendre_eq T.X hM hδ_nn]
    rw [hRb_val, mul_div_cancel_left₀ _ hb_pos.ne']
  obtain ⟨hRC_RL, hRL_R1, hRJ_inf⟩ := operational_bridge_R_C_eq_R_L_eq_R_1 T.toLossTable D hD0 hD1
  have hR1 : R_b T.toLossTable 1 D = hammingRateFormula T.X ((D : ℝ) / (p : ℝ)) := by
    have h1 := hRb_eq 1
    rw [show ((1 : ℕ+).1 : ℝ) = 1 from by rw [show ((1 : ℕ+).1 : ℕ) = 1 from rfl, Nat.cast_one],
      div_one] at h1
    exact h1
  have hRJ_eq : R_J T.toLossTable D hD0 = hammingRateFormula T.X ((D : ℝ) / (p : ℝ)) := by
    rw [hRJ_inf]
    have hfun : (fun b : ℕ+ => R_b T.toLossTable b D / (b.1 : ℝ)) =
        fun _ => hammingRateFormula T.X ((D : ℝ) / (p : ℝ)) := by
      funext b
      exact hRb_eq b
    rw [hfun, ciInf_const]
  have hRC_eq : R_C T.toLossTable D hD0 = hammingRateFormula T.X ((D : ℝ) / (p : ℝ)) := by
    rw [hRC_RL, hRL_R1, hR1]
  exact ⟨hRJ_eq.trans hRC_eq.symm, hRC_RL, hRb_eq, hRJ_eq⟩

/-- One-price Hamming loss tables already have concave `g` (`g = gHat`). -/
theorem one_price_hamming_g_concave (T : MetricLossTable) (p : ℚ)
    (hp : IsOnePriceHamming T p) (μ : Fin T.X → ℝ) (hμ : IsProbDist μ) :
    g T.toLossTable μ = gHat T.toLossTable μ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Rat.cast_pos.mpr hp.1
  have h_eval : ∀ (ν : Fin T.X → ℝ), IsProbDist ν →
      g T.toLossTable ν =
        (p : ℝ) * (1 - Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x : Fin T.X => ν x)) := by
    intro ν hν
    have hq_eq : ∀ q : Fin T.Q,
        h_q T.toLossTable ν q =
          (p : ℝ) * (1 - Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x : Fin T.X => ν x)) := by
      intro q
      let eAX : Fin T.A ≃ Fin T.X :=
        { toFun := fun a => ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
          invFun := fun x => ⟨x.1, Nat.lt_of_lt_of_eq x.2 T.eq_dim.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have ha_eq : ∀ a : Fin T.A,
          ∑ x : Fin T.X, ν x * (T.c x q a : ℝ) = (p : ℝ) * (1 - ν (eAX a)) := by
        intro a
        have hterm : ∀ x : Fin T.X,
            ν x * (T.c x q a : ℝ) = if x = eAX a then 0 else ν x * (p : ℝ) := by
          intro x
          by_cases hx : x = eAX a
          · subst hx
            have hdiag : T.c (eAX a) q a = 0 := by
              have h1 := T.diag_zero (eAX a) q
              have h2 : (⟨(eAX a).1, Nat.lt_of_lt_of_eq (eAX a).2 T.eq_dim.symm⟩ : Fin T.A) = a :=
                Fin.ext rfl
              rwa [h2] at h1
            rw [hdiag, Rat.cast_zero, mul_zero]
            simp
          · simp only [hx, ↓reduceIte]
            have hne : x.1 ≠ (eAX a).1 := fun h => hx (Fin.ext h)
            have ha' : a = ⟨(eAX a).1, Nat.lt_of_lt_of_eq (eAX a).2 T.eq_dim.symm⟩ := Fin.ext rfl
            rw [ha', hp.2 x (eAX a) q hne]
        calc
          ∑ x : Fin T.X, ν x * (T.c x q a : ℝ)
              = ∑ x : Fin T.X, if x = eAX a then 0 else ν x * (p : ℝ) :=
                Finset.sum_congr rfl (fun x _ => hterm x)
          _ = (p : ℝ) * ∑ x : Fin T.X, (if x = eAX a then 0 else ν x) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun x _ => by
                  by_cases hx : x = eAX a <;> simp [hx, mul_comm])
          _ = (p : ℝ) * (1 - ν (eAX a)) := by
                congr 1
                have hadd : ∑ x : Fin T.X, ((if x = eAX a then 0 else ν x) +
                    (if x = eAX a then ν x else 0)) = ∑ x : Fin T.X, ν x :=
                  Finset.sum_congr rfl (fun x _ => by by_cases hx : x = eAX a <;> simp [hx])
                rw [Finset.sum_add_distrib, hν.2] at hadd
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hadd
                linarith
      apply le_antisymm
      · obtain ⟨xMax, _, hxMax⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hX) ν
        calc
          h_q T.toLossTable ν q ≤ ∑ x : Fin T.X, ν x * (T.c x q (eAX.symm xMax) : ℝ) :=
            Finset.inf'_le _ (Finset.mem_univ (eAX.symm xMax))
          _ = (p : ℝ) * (1 - ν xMax) := by
            rw [ha_eq, eAX.apply_symm_apply]
          _ = (p : ℝ) *
                (1 - Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x : Fin T.X => ν x)) := by
            rw [hxMax]
      · refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
        rw [ha_eq]
        refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
        have hle := Finset.le_sup' ν (Finset.mem_univ (eAX a))
        linarith
    unfold g
    let q0 : Fin T.Q := ⟨0, T.hQ⟩
    apply le_antisymm
    · refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      rw [hq_eq q]
    · calc
        (p : ℝ) * (1 - Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x : Fin T.X => ν x))
            = h_q T.toLossTable ν q0 := (hq_eq q0).symm
        _ ≤ Finset.univ.sup' (fin_univ_nonempty T.hQ) (fun q => h_q T.toLossTable ν q) :=
            Finset.le_sup' _ (Finset.mem_univ q0)
  refine le_antisymm (g_le_gHat T.toLossTable hμ) (csSup_le (gHat_set_nonempty T.toLossTable hμ) ?_)
  rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
  rw [h_eval μ hμ]
  have hterm_eq : ∑ i : Fin n, lam i * g T.toLossTable (ps i) =
      (p : ℝ) * (1 - ∑ i : Fin n, lam i *
        Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x : Fin T.X => ps i x)) := by
    calc
      ∑ i : Fin n, lam i * g T.toLossTable (ps i)
          = ∑ i : Fin n, lam i *
              ((p : ℝ) * (1 - Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x => ps i x))) :=
            Finset.sum_congr rfl (fun i _ => by rw [h_eval (ps i) (hps i)])
      _ = (p : ℝ) * ∑ i : Fin n, (lam i - lam i *
            Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x => ps i x)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (p : ℝ) * ((∑ i : Fin n, lam i) -
            ∑ i : Fin n, lam i * Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x => ps i x)) := by
            rw [Finset.sum_sub_distrib]
      _ = (p : ℝ) * (1 - ∑ i : Fin n, lam i *
            Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x => ps i x)) := by rw [hlam.2]
  rw [hterm_eq]
  refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
  have hmax_le : Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x : Fin T.X => μ x) ≤
      ∑ i : Fin n, lam i *
        Finset.univ.sup' (fin_univ_nonempty T.hX) (fun x : Fin T.X => ps i x) := by
    refine Finset.sup'_le (fin_univ_nonempty T.hX) _ (fun x _ => ?_)
    rw [← hsplit x]
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y => ps i y) (Finset.mem_univ x))
      (hlam.1 i)
  linarith

/-- Exact integer-power decidability criterion for `hammingRateFormula` at rational `(a/b, r)`. -/
theorem hammingRateFormula_lt_rat_iff_nat (M : ℕ) (hM : 2 ≤ M)
    (a b rnum rden : ℕ) (ha0 : 0 < a) (hb0 : 0 < b) (hrden : 0 < rden)
    (hlt_thresh : (a : ℚ) / (b : ℚ) < 1 - 1 / (M : ℚ)) :
    hammingRateFormula M ((a : ℝ) / (b : ℝ)) < (rnum : ℝ) / (rden : ℝ) ↔
      (M ^ b * a ^ a * (b - a) ^ (b - a)) ^ rden <
        (b ^ b * (M - 1) ^ a) ^ rden * 2 ^ (b * rnum) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have ha_lt_b : a < b := by
    have hltR : (a : ℚ) / (b : ℚ) < 1 := lt_trans hlt_thresh (by
      have : (0 : ℚ) < 1 / (M : ℚ) := div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < M))
      linarith)
    have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb0
    rw [div_lt_one hbQ] at hltR
    exact_mod_cast hltR
  have hba_pos : 0 < b - a := Nat.sub_pos_of_lt ha_lt_b
  have hbaR_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr hba_pos
  have hδ_lt : (a : ℝ) / (b : ℝ) < 1 - 1 / (M : ℝ) := by
    have hltR := Rat.cast_lt (K := ℝ).mpr hlt_thresh
    push_cast at hltR
    exact hltR
  have hnot : ¬ (1 - 1 / (M : ℝ) ≤ (a : ℝ) / (b : ℝ)) := not_le_of_gt hδ_lt
  have hF_eq : (b : ℝ) * hammingRateFormula M ((a : ℝ) / (b : ℝ)) =
      log2 (((M : ℝ) ^ b * (a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a)) /
        ((b : ℝ) ^ b * ((M : ℝ) - 1) ^ a)) := by
    dsimp [hammingRateFormula]
    simp only [hnot, ↓reduceIte]
    have hbin_eq : (b : ℝ) * binEntropy ((a : ℝ) / (b : ℝ)) =
        -(a : ℝ) * log2 ((a : ℝ) / (b : ℝ)) -
          ((b - a : ℕ) : ℝ) * log2 (((b - a : ℕ) : ℝ) / (b : ℝ)) := by
      unfold binEntropy shannonEntropy
      rw [Fintype.sum_bool]
      have h1m : 1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
        rw [Nat.cast_sub ha_lt_b.le]
        field_simp [hb_pos.ne']
      have hne1 : (a : ℝ) / (b : ℝ) ≠ 0 := (div_pos ha_pos hb_pos).ne'
      have hne2 : ((b - a : ℕ) : ℝ) / (b : ℝ) ≠ 0 := (div_pos hbaR_pos hb_pos).ne'
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hif1 : (if (a : ℝ) / (b : ℝ) = 0 then (0 : ℝ) else
          ((a : ℝ) / (b : ℝ)) * log2 ((a : ℝ) / (b : ℝ))) =
          ((a : ℝ) / (b : ℝ)) * log2 ((a : ℝ) / (b : ℝ)) := by
        simp only [hne1, ↓reduceIte]
      have hif2 : (if 1 - (a : ℝ) / (b : ℝ) = 0 then (0 : ℝ) else
          (1 - (a : ℝ) / (b : ℝ)) * log2 (1 - (a : ℝ) / (b : ℝ))) =
          (((b - a : ℕ) : ℝ) / (b : ℝ)) * log2 (((b - a : ℕ) : ℝ) / (b : ℝ)) := by
        rw [h1m]
        simp only [hne2, ↓reduceIte]
      rw [hif1, hif2]
      field [hb_pos.ne']
    have hnum_pos : 0 < (M : ℝ) ^ b * (a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a) := by positivity
    have hden_pos : 0 < (b : ℝ) ^ b * ((M : ℝ) - 1) ^ a := by positivity
    rw [log2_div_sub hnum_pos hden_pos, log2_mul_add (mul_pos (pow_pos hM_pos b) (pow_pos ha_pos a))
      (pow_pos hbaR_pos (b - a)), log2_mul_add (pow_pos hM_pos b) (pow_pos ha_pos a),
      log2_mul_add (pow_pos hb_pos b) (pow_pos hM1_pos a),
      log2_pow_eq hM_pos b, log2_pow_eq ha_pos a, log2_pow_eq hbaR_pos (b - a),
      log2_pow_eq hb_pos b, log2_pow_eq hM1_pos a]
    have hsub_mul : (b : ℝ) * (log2 (M : ℝ) - binEntropy ((a : ℝ) / (b : ℝ)) -
        (a : ℝ) / (b : ℝ) * log2 ((M : ℝ) - 1)) =
        (b : ℝ) * log2 (M : ℝ) - (b : ℝ) * binEntropy ((a : ℝ) / (b : ℝ)) -
          (a : ℝ) * log2 ((M : ℝ) - 1) := by
      have ha_mul : (b : ℝ) * ((a : ℝ) / (b : ℝ)) = (a : ℝ) := by field_simp [hb_pos.ne']
      rw [mul_sub, mul_sub, ← mul_assoc, ha_mul]
    rw [hsub_mul, hbin_eq, log2_div_sub ha_pos hb_pos, log2_div_sub hbaR_pos hb_pos]
    have hba_add : ((b - a : ℕ) : ℝ) + (a : ℝ) = (b : ℝ) := by
      rw [Nat.cast_sub ha_lt_b.le]; ring
    have hlogb_sum : ((b - a : ℕ) : ℝ) * log2 (b : ℝ) + (a : ℝ) * log2 (b : ℝ) =
        (b : ℝ) * log2 (b : ℝ) := by rw [← add_mul, hba_add]
    linarith
  let num : ℕ := M ^ b * a ^ a * (b - a) ^ (b - a)
  let den : ℕ := b ^ b * (M - 1) ^ a
  have hnum_pos : (0 : ℝ) < (num : ℝ) := by
    dsimp [num]; push_cast; positivity
  have hden_pos : (0 : ℝ) < (den : ℝ) := by
    dsimp [den]
    have hM1N : 1 ≤ M - 1 := by omega
    have : 0 < b ^ b * (M - 1) ^ a := mul_pos (pow_pos hb0 b) (pow_pos hM1N a)
    exact Nat.cast_pos.mpr this
  have hnum_cast : (num : ℝ) = (M : ℝ) ^ b * (a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a) := by
    dsimp [num]; push_cast; rfl
  have hden_cast : (den : ℝ) = (b : ℝ) ^ b * ((M : ℝ) - 1) ^ a := by
    dsimp [den]
    have h1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    push_cast
    rw [h1]
  rw [← hnum_cast, ← hden_cast] at hF_eq
  have hrden_pos : (0 : ℝ) < (rden : ℝ) := Nat.cast_pos.mpr hrden
  have hequiv1 : hammingRateFormula M ((a : ℝ) / (b : ℝ)) < (rnum : ℝ) / (rden : ℝ) ↔
      (rden : ℝ) * ((b : ℝ) * hammingRateFormula M ((a : ℝ) / (b : ℝ))) <
        (b : ℝ) * (rnum : ℝ) := by
    rw [lt_div_iff₀ hrden_pos]
    constructor <;> intro h <;> nlinarith [hb_pos, hrden_pos]
  rw [hequiv1, hF_eq]
  have hlog_lhs : (rden : ℝ) * log2 ((num : ℝ) / (den : ℝ)) =
      log2 ((num : ℝ) ^ rden / (den : ℝ) ^ rden) := by
    rw [log2_div_sub hnum_pos hden_pos,
      log2_div_sub (pow_pos hnum_pos rden) (pow_pos hden_pos rden),
      log2_pow_eq hnum_pos rden, log2_pow_eq hden_pos rden]
    ring
  have hlog_rhs : (b : ℝ) * (rnum : ℝ) = log2 ((2 : ℝ) ^ (b * rnum)) := by
    rw [log2_pow_eq (by norm_num) (b * rnum), log2_two, mul_one, Nat.cast_mul]
  rw [hlog_lhs, hlog_rhs]
  have hlog_iff : log2 ((num : ℝ) ^ rden / (den : ℝ) ^ rden) < log2 ((2 : ℝ) ^ (b * rnum)) ↔
      (num : ℝ) ^ rden / (den : ℝ) ^ rden < (2 : ℝ) ^ (b * rnum) := by
    unfold log2
    rw [div_lt_div_iff_of_pos_right log_two_pos]
    exact Real.log_lt_log_iff (div_pos (pow_pos hnum_pos rden) (pow_pos hden_pos rden))
      (pow_pos (by norm_num) _)
  rw [hlog_iff, div_lt_iff₀ (pow_pos hden_pos rden)]
  have hcast_iff : (num : ℝ) ^ rden < (2 : ℝ) ^ (b * rnum) * (den : ℝ) ^ rden ↔
      num ^ rden < den ^ rden * 2 ^ (b * rnum) := by
    have heq : (2 : ℝ) ^ (b * rnum) * (den : ℝ) ^ rden =
        ((den ^ rden * 2 ^ (b * rnum) : ℕ) : ℝ) := by
      push_cast; ring
    have heq2 : (num : ℝ) ^ rden = ((num ^ rden : ℕ) : ℝ) := by push_cast; rfl
    rw [heq, heq2]
    exact Nat.cast_lt
  exact hcast_iff

/-- Algebraic lower bound for `hammingRateFormula` below `1` (§21.1 / §21.5). -/
theorem one_price_hamming_lower_bound_ineq (M : ℕ) (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    (1 - δ) * log2 (M : ℝ) - 1 ≤ hammingRateFormula M δ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  by_cases hδ_ge : 1 - 1 / (M : ℝ) ≤ δ
  · dsimp [hammingRateFormula]
    simp only [hδ_ge, ↓reduceIte]
    have hlogM_le_M : log2 (M : ℝ) ≤ (M : ℝ) := by
      have hpow : (M : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      have hle := log2_le_log2 hMpos hpow
      rwa [log2_pow_eq (by norm_num) M, log2_two, mul_one] at hle
    have h1d_le : 1 - δ ≤ 1 / (M : ℝ) := by linarith
    have hmul : (1 - δ) * log2 (M : ℝ) ≤ (1 / (M : ℝ)) * (M : ℝ) :=
      mul_le_mul h1d_le hlogM_le_M (log2_nonneg hMge1) (div_nonneg zero_le_one hMpos.le)
    have hMM : (1 / (M : ℝ)) * (M : ℝ) = 1 := one_div_mul_cancel hMpos.ne'
    linarith
  · dsimp [hammingRateFormula]
    simp only [hδ_ge, ↓reduceIte]
    have hbin1 : binEntropy δ ≤ 1 := (binEntropy_bounds ⟨hδ0, hδ1.le⟩).2
    have hlog_le : log2 ((M : ℝ) - 1) ≤ log2 (M : ℝ) :=
      log2_le_log2 hM1_pos (by linarith)
    have hmul : δ * log2 ((M : ℝ) - 1) ≤ δ * log2 (M : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hδ0
    linarith

/-- Universal `{L, H}` metric lower bound below `L` (`§21.1`, reusable by `Ch07`). -/
theorem one_price_metric_lower_bound (T : MetricLossTable) (L H : ℚ)
    (hLH : InMetricClassLH L H T) (D : ℚ) (hD0 : 0 ≤ D) (hDL : D < L) :
    (1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1 ≤ R_J T.toLossTable D hD0 := by
  by_cases hX1 : T.X = 1
  · rw [hX1, Nat.cast_one, log2_one, mul_zero, zero_sub]
    linarith [R_J_nonneg T.toLossTable D hD0]
  · have hM : 2 ≤ T.X := by have := T.hX; omega
    have hL_pos : 0 < L := hLH.1
    have hL_le_one : L ≤ 1 := by
      let x0 : Fin T.X := ⟨0, by omega⟩
      let y0 : Fin T.X := ⟨1, by omega⟩
      let q0 : Fin T.Q := ⟨0, T.hQ⟩
      have hne : x0.1 ≠ y0.1 := by simp [x0, y0]
      have hmem := hLH.2.2.2 x0 y0 q0 hne
      have hle1 : T.c x0 q0 ⟨y0.1, Nat.lt_of_lt_of_eq y0.2 T.eq_dim.symm⟩ ≤ 1 :=
        (T.h_bounds x0 q0 _).2
      rcases hmem with hl | hh
      · linarith
      · linarith [hLH.2.1]
    have hD_le_one : D ≤ 1 := le_trans hDL.le hL_le_one
    let T_low : MetricLossTable :=
      { X := T.X
        Q := 1
        A := T.X
        hX := T.hX
        hQ := Nat.one_pos
        hA := T.hX
        c := fun x _ a => if x.1 = a.1 then 0 else L
        h_bounds := fun x _ a => by
          by_cases h : x.1 = a.1
          · simp [h]
          · simp [h, hL_pos.le, hL_le_one]
        h_row_min := fun x _ => ⟨x, by simp⟩
        eq_dim := rfl
        diag_zero := fun x _ => by simp
        symm := fun x y _ => by by_cases h : x.1 = y.1 <;> simp [h, eq_comm]
        tri := fun x y z _ => by
          dsimp
          split_ifs <;> first | linarith | (exfalso; omega) }
    have h_one : IsOnePriceHamming T_low L := ⟨hL_pos, fun x y _ hxy => by simp [T_low, hxy]⟩
    have hle_entry : ∀ (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A),
        T_low.c x 0 ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩ ≤ T.c x q a := by
      intro x q a
      by_cases h : x.1 = a.1
      · simp [T_low, h, (T.h_bounds x q a).1]
      · simp only [T_low, h, ↓reduceIte]
        let y : Fin T.X := ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
        have ha_eq : a = ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ := Fin.ext rfl
        rw [ha_eq]
        rcases hLH.2.2.2 x y q h with hl | hh
        · rw [hl]
        · rw [hh]; exact hLH.2.1.le
    have hKJ_le : ∀ b : ℕ+, K_J T_low.toLossTable b D hD0 ≤ K_J T.toLossTable b D hD0 := by
      intro b
      classical
      obtain ⟨hKle, hK1, cov, hcov, hfeas⟩ := K_J_spec T.toLossTable b D hD0
      let q0 : Fin b.1 → Fin T.Q := fun _ => ⟨0, T.hQ⟩
      have hfeas_low : ∀ k, ∃ dec : JDecoder T_low.toLossTable b.1,
          IsJFeasible T_low.toLossTable b D (cov k) dec := by
        intro k
        obtain ⟨dec, hdec⟩ := hfeas k
        let decLow : JDecoder T_low.toLossTable b.1 := fun _ i =>
          { probs := fun a => (dec q0 i).probs ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim.symm⟩
            nonneg := fun a => (dec q0 i).nonneg _
            sum_one := by
              let eAX : Fin T_low.A ≃ Fin T.A :=
                { toFun := fun a => ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim.symm⟩
                  invFun := fun a => ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [← Equiv.sum_comp eAX.symm]
              exact (dec q0 i).sum_one }
        refine ⟨decLow, fun u hu q => ?_⟩
        have hcost := hdec u hu q0
        have hq0 : ∀ i : Fin b.1, (q i).1 = 0 := fun i => Fin.val_eq_zero (q i)
        have hsum_le :
            ∑ i : Fin b.1, ∑ a : Fin T_low.A,
              (decLow q i).probs a * (T_low.c (u i) (q i) a : ℝ) ≤
            ∑ i : Fin b.1, ∑ a : Fin T.A,
              (dec q0 i).probs a * (T.c (u i) (q0 i) a : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          let eAX : Fin T_low.A ≃ Fin T.A :=
            { toFun := fun a => ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim.symm⟩
              invFun := fun a => ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Equiv.sum_comp eAX.symm]
          refine Finset.sum_le_sum (fun a _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ ((dec q0 i).nonneg a)
          have hqi : q i = 0 := Fin.ext (hq0 i)
          rw [hqi]
          exact_mod_cast hle_entry (u i) (q0 i) a
        exact le_trans hsum_le hcost
      exact Nat.find_min' (exists_exact_J_cover T_low.toLossTable b D hD0)
        ⟨hKle, hK1, cov, hcov, hfeas_low⟩
    have hRJ_le : R_J T_low.toLossTable D hD0 ≤ R_J T.toLossTable D hD0 := by
      refine le_ciInf (fun b => ?_)
      have hbdd : BddBelow (Set.range (fun b' : ℕ+ =>
          log2 (K_J T_low.toLossTable b' D hD0 : ℝ) / (b'.1 : ℝ))) :=
        ⟨0, by
          rintro _ ⟨b', rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T_low.toLossTable b' D hD0))
            (Nat.cast_nonneg _)⟩
      refine le_trans (ciInf_le hbdd b) ?_
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact log2_le_log2 (by exact_mod_cast K_J_ge_one T_low.toLossTable b D hD0)
        (by exact_mod_cast hKJ_le b)
    have hformula := (one_price_hamming_rate_formula T_low hM L h_one D hD0 hD_le_one).2.2.2
    have hδ0 : 0 ≤ (D : ℝ) / (L : ℝ) :=
      div_nonneg (Rat.cast_nonneg.mpr hD0) (Rat.cast_pos.mpr hL_pos).le
    have hδ1 : (D : ℝ) / (L : ℝ) < 1 :=
      (div_lt_one (Rat.cast_pos.mpr hL_pos)).mpr (Rat.cast_lt.mpr hDL)
    have hineq := one_price_hamming_lower_bound_ineq T.X hM hδ0 hδ1
    dsimp [T_low] at hformula
    linarith

end OnePriceHamming

/-! ## Section 3: Metric Extension `Theorem Metr` (§21.1) -/

section MetricExtension

/-- Canonical equivalence `(Fin X × Fin N) ⊕ Fin Y ≃ Fin (X * N + Y)`. -/
def extEquiv (X N Y : ℕ) : (Fin X × Fin N) ⊕ Fin Y ≃ Fin (X * N + Y) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin Y))).trans finSumFinEquiv

/-- Live letter embedding into `Fin (X * N + Y)`. -/
def liveLetter (X N Y : ℕ) (x : Fin X) (u : Fin N) : Fin (X * N + Y) :=
  extEquiv X N Y (Sum.inl (x, u))

/-- Auxiliary letter embedding into `Fin (X * N + Y)`. -/
def auxLetter (X N Y : ℕ) (y : Fin Y) : Fin (X * N + Y) :=
  extEquiv X N Y (Sum.inr y)

/-- Standard cyclic surjection `Fin Y → Fin A` whenever `A ≤ Y`. -/
def defaultSurj (A Y : ℕ) (hA : 0 < A) : Fin Y → Fin A :=
  fun y => ⟨y.1 % A, Nat.mod_lt y.1 hA⟩

lemma defaultSurj_surjective (A Y : ℕ) (hA : 0 < A) (hAY : A ≤ Y) :
    Function.Surjective (defaultSurj A Y hA) := by
  intro a
  refine ⟨⟨a.1, lt_of_lt_of_le a.2 hAY⟩, ?_⟩
  ext
  exact Nat.mod_eq_of_lt a.2

/-- Raw pairwise distance `(21.2)` in normalized `[L, H]` units on `(Fin ρ.X × Fin N) ⊕ Fin Y`. -/
def metricExtPairDist (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A) (q : Fin ρ.Q)
    (a b : (Fin ρ.X × Fin N) ⊕ Fin Y) : ℚ :=
  if a = b then 0
  else match a, b with
    | Sum.inl _, Sum.inl _ => H
    | Sum.inr _, Sum.inr _ => L
    | Sum.inl (x, _), Sum.inr y => L + (H - L) * ρ.c x q (π y)
    | Sum.inr y, Sum.inl (x, _) => L + (H - L) * ρ.c x q (π y)

lemma metricExtPairDist_bounds (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A) (q : Fin ρ.Q) (hLH : L < H)
    (a b : (Fin ρ.X × Fin N) ⊕ Fin Y) (hab : a ≠ b) :
    L ≤ metricExtPairDist ρ L H N Y π q a b ∧
      metricExtPairDist ρ L H N Y π q a b ≤ H := by
  dsimp [metricExtPairDist]
  simp only [hab, ↓reduceIte]
  rcases a with ⟨x, u⟩ | y <;> rcases b with ⟨x', u'⟩ | y'
  · exact ⟨hLH.le, le_rfl⟩
  · have hb := ρ.h_bounds x q (π y')
    exact ⟨by nlinarith [hLH, hb.1], by nlinarith [hLH, hb.2]⟩
  · have hb := ρ.h_bounds x' q (π y)
    exact ⟨by nlinarith [hLH, hb.1], by nlinarith [hLH, hb.2]⟩
  · exact ⟨le_rfl, hLH.le⟩

lemma metricExtPairDist_nonneg (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A) (q : Fin ρ.Q) (hL0 : 0 < L) (hLH : L < H)
    (a b : (Fin ρ.X × Fin N) ⊕ Fin Y) :
    0 ≤ metricExtPairDist ρ L H N Y π q a b := by
  by_cases hab : a = b
  · simp [metricExtPairDist, hab]
  · exact le_trans hL0.le (metricExtPairDist_bounds ρ L H N Y π q hLH a b hab).1

/-- Metric extension `T⁺` (`(21.2)`) on `X⁺ = (X × [N]) ⊔ Y` with entries in `[L, H]`. -/
def metricExtensionTable (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (hN2 : 2 ≤ N) : MetricLossTable where
  X := ρ.X * N + Y
  Q := ρ.Q
  A := ρ.X * N + Y
  hX := Nat.add_pos_left (Nat.mul_pos ρ.hX (by omega)) Y
  hQ := ρ.hQ
  hA := Nat.add_pos_left (Nat.mul_pos ρ.hX (by omega)) Y
  c := fun i q j =>
    metricExtPairDist ρ L H N Y π q
      ((extEquiv ρ.X N Y).symm i) ((extEquiv ρ.X N Y).symm j)
  h_bounds := fun i q j => by
    by_cases hij : (extEquiv ρ.X N Y).symm i = (extEquiv ρ.X N Y).symm j
    · simp [metricExtPairDist, hij]
    · have hb := metricExtPairDist_bounds ρ L H N Y π q hLH _ _ hij
      exact ⟨le_trans hL0.le hb.1, le_trans hb.2 hH1⟩
  h_row_min := fun i q => ⟨i, by simp [metricExtPairDist]⟩
  eq_dim := rfl
  diag_zero := fun i q => by simp [metricExtPairDist]
  symm := fun i j q => by
    dsimp [metricExtPairDist]
    by_cases hij : (extEquiv ρ.X N Y).symm i = (extEquiv ρ.X N Y).symm j
    · have hji : (extEquiv ρ.X N Y).symm j = (extEquiv ρ.X N Y).symm i := hij.symm
      split_ifs
      rfl
    · have hji : (extEquiv ρ.X N Y).symm j ≠ (extEquiv ρ.X N Y).symm i := fun h => hij h.symm
      split_ifs
      rcases (extEquiv ρ.X N Y).symm i with ⟨x, u⟩ | y <;>
        rcases (extEquiv ρ.X N Y).symm j with ⟨x', u'⟩ | y' <;> rfl
  tri := fun i j k q => by
    let a := (extEquiv ρ.X N Y).symm i
    let b := (extEquiv ρ.X N Y).symm j
    let c := (extEquiv ρ.X N Y).symm k
    change metricExtPairDist ρ L H N Y π q a c ≤
      metricExtPairDist ρ L H N Y π q a b + metricExtPairDist ρ L H N Y π q b c
    by_cases hac : a = c
    · rw [hac]
      simp only [metricExtPairDist, ↓reduceIte]
      exact add_nonneg (metricExtPairDist_nonneg ρ L H N Y π q hL0 hLH c b)
        (metricExtPairDist_nonneg ρ L H N Y π q hL0 hLH b c)
    · by_cases hab : a = b
      · rw [hab]; simp only [metricExtPairDist, ↓reduceIte, zero_add, le_rfl]
      · by_cases hbc : b = c
        · rw [hbc]; simp only [metricExtPairDist, ↓reduceIte, add_zero, le_rfl]
        · have h1 := (metricExtPairDist_bounds ρ L H N Y π q hLH a c hac).2
          have h2 := (metricExtPairDist_bounds ρ L H N Y π q hLH a b hab).1
          have h3 := (metricExtPairDist_bounds ρ L H N Y π q hLH b c hbc).1
          linarith [hH2L]

/-- Metric axioms (`metric_extension_axioms`, §21.1): off-diagonal entries lie in `[L, H]`,
    both endpoints occur when `ρ.A + 1 ≤ Y` and `π` is surjective, and binary `ρ` yields
    `InMetricClassLH`. -/
theorem metric_extension_axioms (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A) (hπ : Function.Surjective π)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (hN2 : 2 ≤ N) (hY : ρ.A + 1 ≤ Y) :
    let Tplus := metricExtensionTable ρ L H N Y π hL0 hLH hH2L hH1 hN2
    (∀ i q, Tplus.c i q i = 0) ∧
    (∀ i j q, Tplus.c i q j = Tplus.c j q i) ∧
    (∀ i j k q, Tplus.c i q k ≤ Tplus.c i q j + Tplus.c j q k) ∧
    (∀ i j q, i ≠ j → L ≤ Tplus.c i q j ∧ Tplus.c i q j ≤ H) ∧
    (∃ i₁ j₁ q₁, i₁ ≠ j₁ ∧ Tplus.c i₁ q₁ j₁ = L) ∧
    (∃ i₂ j₂ q₂, i₂ ≠ j₂ ∧ Tplus.c i₂ q₂ j₂ = H) ∧
    (∀ a : Fin ρ.A, ∃ y : Fin Y, π y = a) ∧
    ((∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1) → InMetricClassLH L H Tplus) := by
  intro Tplus
  have hY2 : 2 ≤ Y := le_trans (Nat.succ_le_succ ρ.hA) hY
  let y0 : Fin Y := ⟨0, by omega⟩
  let y1 : Fin Y := ⟨1, by omega⟩
  let x0 : Fin ρ.X := ⟨0, ρ.hX⟩
  let u0 : Fin N := ⟨0, by omega⟩
  let u1 : Fin N := ⟨1, by omega⟩
  let q0 : Fin ρ.Q := ⟨0, ρ.hQ⟩
  refine ⟨fun i q => Tplus.diag_zero i q, fun i j q => Tplus.symm i j q,
    fun i j k q => Tplus.tri i j k q, fun i j q hij => ?_, ?_, ?_, fun a => hπ a, fun hbin => ?_⟩
  · have hne : (extEquiv ρ.X N Y).symm i ≠ (extEquiv ρ.X N Y).symm j :=
      fun he => hij ((extEquiv ρ.X N Y).symm.injective he)
    exact metricExtPairDist_bounds ρ L H N Y π q hLH _ _ hne
  · refine ⟨auxLetter ρ.X N Y y0, auxLetter ρ.X N Y y1, q0, ?_, ?_⟩
    · intro h
      have hinj := (extEquiv ρ.X N Y).injective h
      have hy : y0 = y1 := Sum.inr.inj hinj
      have hv := congrArg Fin.val hy
      simp [y0, y1] at hv
    · have hne : (Sum.inr y0 : (Fin ρ.X × Fin N) ⊕ Fin Y) ≠ Sum.inr y1 := by
        intro h
        have hv := congrArg Fin.val (Sum.inr.inj h)
        simp [y0, y1] at hv
      dsimp [Tplus, metricExtensionTable, auxLetter]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [metricExtPairDist, hne]
  · refine ⟨liveLetter ρ.X N Y x0 u0, liveLetter ρ.X N Y x0 u1, q0, ?_, ?_⟩
    · intro h
      have hinj := (extEquiv ρ.X N Y).injective h
      have hu : (x0, u0) = (x0, u1) := Sum.inl.inj hinj
      have hv := congrArg (fun p => p.2.1) hu
      simp [u0, u1] at hv
    · have hne : (Sum.inl (x0, u0) : (Fin ρ.X × Fin N) ⊕ Fin Y) ≠ Sum.inl (x0, u1) := by
        intro h
        have hv := congrArg (fun p => p.2.1) (Sum.inl.inj h)
        simp [u0, u1] at hv
      dsimp [Tplus, metricExtensionTable, liveLetter]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [metricExtPairDist, hne]
  · refine ⟨hL0, hLH, hH2L, fun i j q hij => ?_⟩
    let i0 : Fin (ρ.X * N + Y) := ⟨i.1, i.2⟩
    let j0 : Fin (ρ.X * N + Y) := ⟨j.1, j.2⟩
    have hij' : i0 ≠ j0 := fun he => hij (congrArg Fin.val he)
    have hne : (extEquiv ρ.X N Y).symm i0 ≠ (extEquiv ρ.X N Y).symm j0 :=
      fun he => hij' ((extEquiv ρ.X N Y).symm.injective he)
    let q0 : Fin ρ.Q := q
    change metricExtPairDist ρ L H N Y π q0
      ((extEquiv ρ.X N Y).symm i0) ((extEquiv ρ.X N Y).symm j0) = L ∨
      metricExtPairDist ρ L H N Y π q0
        ((extEquiv ρ.X N Y).symm i0) ((extEquiv ρ.X N Y).symm j0) = H
    dsimp [metricExtPairDist]
    simp only [hne, ↓reduceIte]
    rcases (extEquiv ρ.X N Y).symm i0 with ⟨x, u⟩ | y <;>
      rcases (extEquiv ρ.X N Y).symm j0 with ⟨x', u'⟩ | y' <;> dsimp only
    · exact Or.inr rfl
    · rcases hbin x q0 (π y') with h0 | h1
      · left; rw [h0]; ring
      · right; rw [h1]; ring
    · rcases hbin x' q0 (π y) with h0 | h1
      · left; rw [h0]; ring
      · right; rw [h1]; ring
    · exact Or.inl rfl

/-- Sufficient tag count `N = 2 ^ ⌈S * (P + 1)⌉` satisfies `(21.1)` when `S ≥ 1` and `P > 0`. -/
lemma ceil_tag_count_satisfies_21_1 (S : ℝ) (P : ℚ) (hS1 : 1 ≤ S) (hP0 : 0 < P) :
    let N : ℕ := 2 ^ Nat.ceil (S * ((P : ℝ) + 1))
    2 ≤ N ∧ (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-S * ((P : ℝ) + 1)) ≤
      (2 : ℝ) ^ (-S * (P : ℝ))) := by
  intro N
  have hSP1_pos : 0 < S * ((P : ℝ) + 1) := by
    have hP0R : (0 : ℝ) < (P : ℝ) := Rat.cast_pos.mpr hP0
    have hS0 : 0 < S := by linarith
    positivity
  have he_pos : 1 ≤ Nat.ceil (S * ((P : ℝ) + 1)) := Nat.ceil_pos.mpr hSP1_pos
  have hN2 : 2 ≤ N := by
    dsimp [N]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Nat.ceil (S * ((P : ℝ) + 1)) := Nat.pow_le_pow_right (by decide) he_pos
  refine ⟨hN2, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hceil : S * ((P : ℝ) + 1) ≤ (Nat.ceil (S * ((P : ℝ) + 1)) : ℝ) := Nat.le_ceil _
  have h2pow : (2 : ℝ) ^ (S * ((P : ℝ) + 1)) ≤ (N : ℝ) := by
    dsimp [N]
    have hNcast : ((2 ^ Nat.ceil (S * ((P : ℝ) + 1)) : ℕ) : ℝ) =
        (2 : ℝ) ^ (Nat.ceil (S * ((P : ℝ) + 1)) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rfl
    rw [hNcast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  have hinv_le : 1 / (N : ℝ) ≤ (2 : ℝ) ^ (-S * ((P : ℝ) + 1)) := by
    rw [show -S * ((P : ℝ) + 1) = -(S * ((P : ℝ) + 1)) by ring, Real.rpow_neg (by norm_num),
      ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _) h2pow
  have h2S_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ S := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ S := Real.rpow_le_rpow_of_exponent_le (by norm_num) hS1
  have h2negS_le : (2 : ℝ) ^ (-S) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2S_ge2
  have hmul_eq : (2 : ℝ) ^ (-S * ((P : ℝ) + 1)) =
      (2 : ℝ) ^ (-S * (P : ℝ)) * (2 : ℝ) ^ (-S) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  have h2negSP_pos : 0 < (2 : ℝ) ^ (-S * (P : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h1m_le : 1 - 1 / (N : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one hN_pos.le
    linarith
  have h2negSP1_nn : 0 ≤ (2 : ℝ) ^ (-S * ((P : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
  calc
    1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-S * ((P : ℝ) + 1))
        ≤ (2 : ℝ) ^ (-S * ((P : ℝ) + 1)) + 1 * (2 : ℝ) ^ (-S * ((P : ℝ) + 1)) :=
          add_le_add hinv_le (mul_le_mul_of_nonneg_right h1m_le h2negSP1_nn)
    _ = (2 : ℝ) ^ (-S * (P : ℝ)) * (2 * (2 : ℝ) ^ (-S)) := by rw [hmul_eq]; ring
    _ ≤ (2 : ℝ) ^ (-S * (P : ℝ)) * (2 * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2negS_le (by norm_num))
            h2negSP_pos.le
    _ = (2 : ℝ) ^ (-S * (P : ℝ)) := by ring

/-- Lower bound direction of `(21.3)`: `2 ^ (-s * b * P) * V_b ρ b s ≤ V_b Tplus b (s / (H - L))`
    for all `s ≥ 0`. -/
theorem metric_extension_V_b_ge (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A) (hπ : Function.Surjective π)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (hN2 : 2 ≤ N) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    let Tplus := metricExtensionTable ρ L H N Y π hL0 hLH hH2L hH1 hN2
    let P : ℚ := L / (H - L)
    (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * V_b ρ b s ≤
      V_b Tplus.toLossTable b (s / ((H : ℝ) - (L : ℝ))) := by
  classical
  intro Tplus P
  have hHL_pos : (0 : ℝ) < (H : ℝ) - (L : ℝ) := by exact_mod_cast sub_pos.mpr hLH
  have hs_norm_nn : 0 ≤ s / ((H : ℝ) - (L : ℝ)) := div_nonneg hs hHL_pos.le
  let repY : Fin ρ.A → Fin Y := fun a => (hπ a).choose
  have hrepY : ∀ a : Fin ρ.A, π (repY a) = a := fun a => (hπ a).choose_spec
  let auxAct : Fin ρ.A → Fin Tplus.A := fun a => auxLetter ρ.X N Y (repY a)
  let projX : Fin Tplus.X → Fin ρ.X := fun i =>
    match (extEquiv ρ.X N Y).symm i with
    | Sum.inl (x, _) => x
    | Sum.inr _ => ⟨0, ρ.hX⟩
  let projWord : Word Tplus.X b.1 → Word ρ.X b.1 := fun w k => projX (w k)
  let pushAuxSimplex : Simplex ρ.A ρ.hA → Simplex Tplus.A Tplus.hA := fun sa =>
    { probs := fun a' => ∑ a : Fin ρ.A, if auxAct a = a' then sa.probs a else 0
      nonneg := fun a' => Finset.sum_nonneg (fun a _ => by
        by_cases h : auxAct a = a' <;> simp [h, sa.nonneg a])
      sum_one := by
        rw [Finset.sum_comm]
        calc
          ∑ a : Fin ρ.A, ∑ a' : Fin Tplus.A, (if auxAct a = a' then sa.probs a else 0)
              = ∑ a : Fin ρ.A, sa.probs a := Finset.sum_congr rfl (fun a _ => by simp)
          _ = 1 := sa.sum_one }
  have haux_cost : ∀ (w_i : Fin Tplus.X) (q_i : Fin ρ.Q) (a : Fin ρ.A),
      (Tplus.c w_i q_i (auxAct a) : ℝ) ≤
        (L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c (projX w_i) q_i a : ℝ) := by
    intro w_i q_i a
    dsimp [Tplus, metricExtensionTable, auxAct, auxLetter, projX, metricExtPairDist]
    simp only [Equiv.symm_apply_apply]
    rcases (extEquiv ρ.X N Y).symm w_i with ⟨x, u⟩ | y
    · have hne : (Sum.inl (x, u) : (Fin ρ.X × Fin N) ⊕ Fin Y) ≠ Sum.inr (repY a) := by
        intro h; cases h
      simp only [hne, ↓reduceIte, hrepY a]
      push_cast
      exact le_rfl
    · by_cases hy : (Sum.inr y : (Fin ρ.X × Fin N) ⊕ Fin Y) = Sum.inr (repY a)
      · simp only [hy, ↓reduceIte, Rat.cast_zero]
        have h1 : 0 ≤ (L : ℝ) := Rat.cast_nonneg.mpr hL0.le
        have h2 : 0 ≤ ((H : ℝ) - (L : ℝ)) * (ρ.c ⟨0, ρ.hX⟩ q_i a : ℝ) :=
          mul_nonneg hHL_pos.le (Rat.cast_nonneg.mpr (ρ.h_bounds _ _ _).1)
        linarith
      · simp only [hy, ↓reduceIte]
        have h2 : 0 ≤ ((H : ℝ) - (L : ℝ)) * (ρ.c ⟨0, ρ.hX⟩ q_i a : ℝ) :=
          mul_nonneg hHL_pos.le (Rat.cast_nonneg.mpr (ρ.h_bounds _ _ _).1)
        linarith
  refine le_csInf ⟨_, _, isProbDist_dirac (word_nonempty Tplus.toLossTable b).some, rfl⟩ ?_
  rintro v ⟨Pplus, hPplus, rfl⟩
  have hbdd_plus : BddAbove { w : ℝ | ∃ l : Word Tplus.X b.1 → ℝ,
      IsUpperVector Tplus.toLossTable b l ∧
      w = ∑ u : Word Tplus.X b.1, Pplus u * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * l u) } := by
    refine ⟨1, ?_⟩
    rintro w ⟨l, hl, rfl⟩
    calc
      ∑ u : Word Tplus.X b.1, Pplus u * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * l u)
          ≤ ∑ u : Word Tplus.X b.1, Pplus u * 1 := Finset.sum_le_sum (fun u _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_norm_nn) (hl.1 u))) (hPplus.1 u))
      _ = 1 := by simpa using hPplus.2
  let P_old : Word ρ.X b.1 → ℝ := fun u =>
    ∑ w : Word Tplus.X b.1, if projWord w = u then Pplus w else 0
  have hP_old : IsProbDist P_old := by
    refine ⟨fun u => Finset.sum_nonneg (fun w _ => by
      by_cases h : projWord w = u <;> simp [h, hPplus.1 w]), ?_⟩
    rw [Finset.sum_comm]
    calc
      ∑ w : Word Tplus.X b.1, ∑ u : Word ρ.X b.1, (if projWord w = u then Pplus w else 0)
          = ∑ w : Word Tplus.X b.1, Pplus w := Finset.sum_congr rfl (fun w _ => by simp)
      _ = 1 := hPplus.2
  have hV_old_le : V_b ρ b s ≤ sSup { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
      w = ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) } := by
    have hbdd_outer : BddBelow { v : ℝ | ∃ P : Word ρ.X b.1 → ℝ, IsProbDist P ∧
        v = sSup { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
          w = ∑ u : Word ρ.X b.1, P u * (2 : ℝ) ^ (-s * l u) } } := by
      refine ⟨0, ?_⟩
      rintro v' ⟨P', hP', rfl⟩
      exact le_trans (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
        (le_csSup ⟨1, by
          rintro w' ⟨l', hl', rfl⟩
          calc
            ∑ u, P' u * (2 : ℝ) ^ (-s * l' u) ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl'.1 u))) (hP'.1 u))
            _ = 1 := by simpa using hP'.2⟩
          ⟨fun _ => (b.1 : ℝ), const_upperVector ρ b, rfl⟩)
    exact csInf_le hbdd_outer ⟨P_old, hP_old, rfl⟩
  have hmul_le_sup :
      (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) *
        sSup { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
          w = ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) } ≤
      sSup { w : ℝ | ∃ l : Word Tplus.X b.1 → ℝ, IsUpperVector Tplus.toLossTable b l ∧
        w = ∑ u : Word Tplus.X b.1, Pplus u * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * l u) } := by
    have h2pos : 0 ≤ (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hne_old : { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
        w = ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) }.Nonempty :=
      ⟨_, fun _ => (b.1 : ℝ), const_upperVector ρ b, rfl⟩
    have hbdd_old : BddAbove { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
        w = ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) } :=
      ⟨1, by
        rintro w ⟨l, hl, rfl⟩
        calc
          ∑ u, P_old u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P_old u * 1 := Finset.sum_le_sum (fun u _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP_old.1 u))
          _ = 1 := by simpa using hP_old.2⟩
    have hmul_eq_csSup :
        (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) *
          sSup { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
            w = ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) } =
        sSup ((fun y : ℝ => (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * y) ''
          { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
            w = ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) }) := by
      have hbdd_img : BddAbove ((fun y : ℝ => (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * y) ''
          { w : ℝ | ∃ l : Word ρ.X b.1 → ℝ, IsUpperVector ρ b l ∧
            w = ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) }) := by
        obtain ⟨M0, hM0⟩ := hbdd_old
        exact ⟨(2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * M0, by
          rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM0 hy) h2pos⟩
      refine (le_antisymm ?_ ?_).symm
      · refine csSup_le (hne_old.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd_old hy) h2pos
      · have h2p : 0 < (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        rw [← le_div_iff₀' h2p]
        refine csSup_le hne_old (fun y hy => ?_)
        rw [le_div_iff₀' h2p]
        exact le_csSup hbdd_img ⟨y, hy, rfl⟩
    rw [hmul_eq_csSup]
    refine csSup_le (Set.Nonempty.image _ hne_old) ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨_, _, dec, hdec⟩ := (upperVector_duality ρ b l).mp hl
    let decPlus : JDecoder Tplus.toLossTable b.1 := fun q i => pushAuxSimplex (dec q i)
    let lPlus : Word Tplus.X b.1 → ℝ := fun w =>
      (b.1 : ℝ) * (L : ℝ) + ((H : ℝ) - (L : ℝ)) * l (projWord w)
    have hlPlus_uv : IsUpperVector Tplus.toLossTable b lPlus := by
      refine isUpperVector_of_jdecoder_bound Tplus.toLossTable b decPlus lPlus ?_ ?_ ?_
      · intro w
        dsimp [lPlus]
        have h1 : 0 ≤ (b.1 : ℝ) * (L : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr hL0.le)
        have h2 : 0 ≤ ((H : ℝ) - (L : ℝ)) * l (projWord w) :=
          mul_nonneg hHL_pos.le (hl.1 _)
        linarith
      · intro w
        dsimp [lPlus]
        have hl_ub : l (projWord w) ≤ (b.1 : ℝ) := hl.2.1 _
        have hH_le1 : (H : ℝ) ≤ 1 := by exact_mod_cast hH1
        calc
          (b.1 : ℝ) * (L : ℝ) + ((H : ℝ) - (L : ℝ)) * l (projWord w)
              ≤ (b.1 : ℝ) * (L : ℝ) + ((H : ℝ) - (L : ℝ)) * (b.1 : ℝ) := by
                gcongr
          _ = (H : ℝ) * (b.1 : ℝ) := by ring
          _ ≤ 1 * (b.1 : ℝ) := mul_le_mul_of_nonneg_right hH_le1 (Nat.cast_nonneg _)
          _ = (b.1 : ℝ) := one_mul _
      · intro w q
        have hpush : ∀ i : Fin b.1,
            ∑ a' : Fin Tplus.A, (decPlus q i).probs a' * (Tplus.c (w i) (q i) a' : ℝ) =
            ∑ a : Fin ρ.A, (dec q i).probs a * (Tplus.c (w i) (q i) (auxAct a) : ℝ) := by
          intro i
          dsimp [decPlus, pushAuxSimplex]
          have hterm : ∀ a' : Fin Tplus.A,
              (∑ a : Fin ρ.A, if auxAct a = a' then (dec q i).probs a else 0) *
                (Tplus.c (w i) (q i) a' : ℝ) =
              ∑ a : Fin ρ.A,
                if auxAct a = a' then (dec q i).probs a * (Tplus.c (w i) (q i) a' : ℝ) else 0 := by
            intro a'
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun a _ => by by_cases h : auxAct a = a' <;> simp [h])
          simp_rw [hterm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun a _ => by simp)
        calc
          ∑ i : Fin b.1, ∑ a' : Fin Tplus.A,
              (decPlus q i).probs a' * (Tplus.c (w i) (q i) a' : ℝ)
              = ∑ i : Fin b.1, ∑ a : Fin ρ.A,
                  (dec q i).probs a * (Tplus.c (w i) (q i) (auxAct a) : ℝ) :=
                Finset.sum_congr rfl (fun i _ => hpush i)
          _ ≤ ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec q i).probs a *
                ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c (projX (w i)) (q i) a : ℝ)) :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ =>
                  mul_le_mul_of_nonneg_left (haux_cost (w i) (q i) a) ((dec q i).nonneg a)))
          _ = ∑ i : Fin b.1, ((L : ℝ) + ((H : ℝ) - (L : ℝ)) *
                ∑ a : Fin ρ.A, (dec q i).probs a * (ρ.c (projX (w i)) (q i) a : ℝ)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                have hadd : ∀ a : Fin ρ.A,
                    (dec q i).probs a *
                      ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c (projX (w i)) (q i) a : ℝ)) =
                    (dec q i).probs a * (L : ℝ) + ((H : ℝ) - (L : ℝ)) *
                      ((dec q i).probs a * (ρ.c (projX (w i)) (q i) a : ℝ)) := fun a => by ring
                simp_rw [hadd, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                  (dec q i).sum_one, one_mul]
          _ = (b.1 : ℝ) * (L : ℝ) + ((H : ℝ) - (L : ℝ)) *
                ∑ i : Fin b.1, ∑ a : Fin ρ.A,
                  (dec q i).probs a * (ρ.c (projX (w i)) (q i) a : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum]
          _ ≤ (b.1 : ℝ) * (L : ℝ) + ((H : ℝ) - (L : ℝ)) * l (projWord w) := by
                gcongr
                exact hdec (projWord w) q
    have hP_eq : (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) *
        (∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u)) =
        ∑ w : Word Tplus.X b.1, Pplus w * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus w) := by
      have hP_cast : (P : ℝ) = (L : ℝ) / ((H : ℝ) - (L : ℝ)) := by
        dsimp [P]; push_cast; rfl
      have hsum_old : ∑ u : Word ρ.X b.1, P_old u * (2 : ℝ) ^ (-s * l u) =
          ∑ w : Word Tplus.X b.1, Pplus w * (2 : ℝ) ^ (-s * l (projWord w)) := by
        dsimp [P_old]
        have hterm : ∀ u : Word ρ.X b.1,
            (∑ w : Word Tplus.X b.1, if projWord w = u then Pplus w else 0) *
              (2 : ℝ) ^ (-s * l u) =
            ∑ w : Word Tplus.X b.1,
              if projWord w = u then Pplus w * (2 : ℝ) ^ (-s * l (projWord w)) else 0 := by
          intro u
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          by_cases h : projWord w = u
          · subst h; simp
          · simp [h]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun w _ => by simp)
      rw [hsum_old, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ))) (Pplus w), mul_assoc]
      congr 1
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      dsimp [lPlus]
      rw [hP_cast]
      field [hHL_pos.ne']
    dsimp only
    rw [hP_eq]
    exact le_csSup hbdd_plus ⟨lPlus, hlPlus_uv, rfl⟩
  exact le_trans
    (mul_le_mul_of_nonneg_left hV_old_le (Real.rpow_nonneg (by norm_num) _)) hmul_le_sup

/-- Exact moment equality `(21.3)`–`(21.4)` on `0 ≤ s ≤ S` under `(21.1)`. -/
theorem metric_extension_V_b_eq (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A) (hπ : Function.Surjective π)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (hN2 : 2 ≤ N) (S : ℝ) (_hS0 : 0 ≤ S)
    (h21_1 : 1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-S * ((L / (H - L) : ℚ) + 1)) ≤
      (2 : ℝ) ^ (-S * (L / (H - L) : ℚ)))
    (b : ℕ+) {s : ℝ} (hs0 : 0 ≤ s) (hsS : s ≤ S) :
    let Tplus := metricExtensionTable ρ L H N Y π hL0 hLH hH2L hH1 hN2
    let P : ℚ := L / (H - L)
    V_b Tplus.toLossTable b (s / ((H : ℝ) - (L : ℝ))) =
      (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * V_b ρ b s := by
  classical
  intro Tplus P
  have hge := metric_extension_V_b_ge ρ L H N Y π hπ hL0 hLH hH2L hH1 hN2 b hs0
  refine le_antisymm ?_ hge
  by_cases hs_zero : s = 0
  · subst hs_zero
    simp only [zero_div, V_b_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul, le_rfl]
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
  have hS_pos : 0 < S := lt_of_lt_of_le hs_pos hsS
  have hHL_pos : (0 : ℝ) < (H : ℝ) - (L : ℝ) := by exact_mod_cast sub_pos.mpr hLH
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Rat.cast_pos.mpr (div_pos hL0 (sub_pos.mpr hLH))
  have h2SP_pos : 0 < (2 : ℝ) ^ (S * (P : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h21_1_scaled :
      (1 / (N : ℝ)) * (2 : ℝ) ^ (S * (P : ℝ)) + (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-S) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h21_1 h2SP_pos.le
    have h1 : (2 : ℝ) ^ (-S * ((P : ℝ) + 1)) * (2 : ℝ) ^ (S * (P : ℝ)) = (2 : ℝ) ^ (-S) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h2 : (2 : ℝ) ^ (-S * (P : ℝ)) * (2 : ℝ) ^ (S * (P : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hP_eq : (P : ℝ) = ((L / (H - L) : ℚ) : ℝ) := rfl
    rw [← hP_eq, add_mul, mul_assoc, h1, h2] at hmul
    exact hmul
  have h21_s :
      (1 / (N : ℝ)) * (2 : ℝ) ^ (s * (P : ℝ)) + (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-s) ≤ 1 := by
    have hseg1 := two_rpow_seg_le (P : ℝ) s S hs0 hsS hS_pos
    have hseg2 := two_rpow_seg_le (-1 : ℝ) s S hs0 hsS hS_pos
    rw [mul_comm (P : ℝ) s, mul_comm (P : ℝ) S] at hseg1
    rw [show (-1 : ℝ) * s = -s by ring, show (-1 : ℝ) * S = -S by ring] at hseg2
    have h1m_nn : 0 ≤ 1 - 1 / (N : ℝ) := by
      have : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    have hcomb1 : (1 / (N : ℝ)) * (2 : ℝ) ^ (s * (P : ℝ)) ≤
        (1 - s / S) * (1 / (N : ℝ)) + (s / S) * ((1 / (N : ℝ)) * (2 : ℝ) ^ (S * (P : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hseg1 (div_nonneg zero_le_one hN_pos.le)
      linarith
    have hcomb2 : (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-s) ≤
        (1 - s / S) * (1 - 1 / (N : ℝ)) + (s / S) * ((1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-S)) := by
      have hm := mul_le_mul_of_nonneg_left hseg2 h1m_nn
      linarith
    have hsS_nn : 0 ≤ s / S := div_nonneg hs0 hS_pos.le
    calc
      (1 / (N : ℝ)) * (2 : ℝ) ^ (s * (P : ℝ)) + (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-s)
          ≤ (1 - s / S) * (1 / (N : ℝ) + (1 - 1 / (N : ℝ))) +
              (s / S) * ((1 / (N : ℝ)) * (2 : ℝ) ^ (S * (P : ℝ)) +
                (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-S)) := by linarith
      _ ≤ (1 - s / S) * 1 + (s / S) * 1 := by
            have h1_eq : 1 / (N : ℝ) + (1 - 1 / (N : ℝ)) = 1 := by ring
            rw [h1_eq, mul_one]
            linarith [mul_le_mul_of_nonneg_left h21_1_scaled hsS_nn]
      _ = 1 := by ring
  obtain ⟨PStar, hPStar, hPStar_eq⟩ := exists_optimal_prior_V_b ρ b hs0
  let liftWord : Word ρ.X b.1 → (Fin b.1 → Fin N) → Word Tplus.X b.1 :=
    fun x u i => liveLetter ρ.X N Y (x i) (u i)
  have hlift_inj : ∀ x₁ u₁ x₂ u₂, liftWord x₁ u₁ = liftWord x₂ u₂ → x₁ = x₂ ∧ u₁ = u₂ := by
    intro x₁ u₁ x₂ u₂ heq
    have hcoord : ∀ i : Fin b.1, x₁ i = x₂ i ∧ u₁ i = u₂ i := by
      intro i
      have hi := congrFun heq i
      dsimp [liftWord, liveLetter] at hi
      have hpair := Sum.inl.inj ((extEquiv ρ.X N Y).injective hi)
      exact ⟨(Prod.ext_iff.mp hpair).1, (Prod.ext_iff.mp hpair).2⟩
    exact ⟨funext (fun i => (hcoord i).1), funext (fun i => (hcoord i).2)⟩
  let Pplus : Word Tplus.X b.1 → ℝ := fun w =>
    ∑ x : Word ρ.X b.1, ∑ u : Fin b.1 → Fin N,
      if liftWord x u = w then PStar x * ((N : ℝ) ^ b.1)⁻¹ else 0
  have hPplus : IsProbDist Pplus := by
    refine ⟨fun w => Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun u _ => by
      by_cases h : liftWord x u = w
      · simp only [h, ↓reduceIte]
        exact mul_nonneg (hPStar.1 x) (inv_nonneg.mpr (pow_nonneg hN_pos.le _))
      · simp [h])), ?_⟩
    rw [Finset.sum_comm]
    have hswap1 : ∑ x : Word ρ.X b.1, ∑ w : Word Tplus.X b.1, ∑ u : Fin b.1 → Fin N,
        (if liftWord x u = w then PStar x * ((N : ℝ) ^ b.1)⁻¹ else 0) =
        ∑ x : Word ρ.X b.1, ∑ u : Fin b.1 → Fin N, ∑ w : Word Tplus.X b.1,
          (if liftWord x u = w then PStar x * ((N : ℝ) ^ b.1)⁻¹ else 0) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    rw [hswap1]
    have hinner : ∀ x : Word ρ.X b.1,
        ∑ u : Fin b.1 → Fin N, ∑ w : Word Tplus.X b.1,
          (if liftWord x u = w then PStar x * ((N : ℝ) ^ b.1)⁻¹ else 0) = PStar x := by
      intro x
      have hconst : ∑ u : Fin b.1 → Fin N, PStar x * ((N : ℝ) ^ b.1)⁻¹ = PStar x := by
        have hcard : Fintype.card (Fin b.1 → Fin N) = N ^ b.1 := by
          simp only [Fintype.card_fun, Fintype.card_fin]
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
          ← mul_assoc, mul_comm ((N : ℝ) ^ b.1) (PStar x), mul_assoc,
          mul_inv_cancel₀ (pow_pos hN_pos _).ne', mul_one]
      simpa using hconst
    simp_rw [hinner, hPStar.2]
  have hs_norm_nn : 0 ≤ s / ((H : ℝ) - (L : ℝ)) := div_nonneg hs0 hHL_pos.le
  have hbdd_outer : BddBelow { v : ℝ | ∃ P' : Word Tplus.X b.1 → ℝ, IsProbDist P' ∧
      v = sSup { w : ℝ | ∃ l : Word Tplus.X b.1 → ℝ, IsUpperVector Tplus.toLossTable b l ∧
        w = ∑ u : Word Tplus.X b.1, P' u * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * l u) } } := by
    refine ⟨0, ?_⟩
    rintro v ⟨P', hP', rfl⟩
    exact le_trans (Finset.sum_nonneg (fun u _ =>
      mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
      (le_csSup ⟨1, by
        rintro w ⟨l, hl, rfl⟩
        calc
          ∑ u, P' u * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * l u) ≤ ∑ u, P' u * 1 :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_norm_nn) (hl.1 u)))
              (hP'.1 u))
          _ = 1 := by simpa using hP'.2⟩
        ⟨fun _ => (b.1 : ℝ), const_upperVector Tplus.toLossTable b, rfl⟩)
  refine le_trans (csInf_le hbdd_outer ⟨Pplus, hPplus, rfl⟩) ?_
  refine csSup_le ⟨_, fun _ => (b.1 : ℝ), const_upperVector Tplus.toLossTable b, rfl⟩ ?_
  rintro _ ⟨lPlus, hlPlus, rfl⟩
  obtain ⟨_, _, decPlus, hdecPlus⟩ := (upperVector_duality Tplus.toLossTable b lPlus).mp hlPlus
  let projAct : Fin ρ.Q → Fin Tplus.A → Fin ρ.A := fun q a' =>
    match (extEquiv ρ.X N Y).symm a' with
    | Sum.inl (x₀, _) => (ρ.h_row_min x₀ q).choose
    | Sum.inr y => π y
  let pullSimplex : Fin ρ.Q → Simplex Tplus.A Tplus.hA → Simplex ρ.A ρ.hA := fun q sA =>
    { probs := fun a => ∑ a' : Fin Tplus.A, if projAct q a' = a then sA.probs a' else 0
      nonneg := fun a => Finset.sum_nonneg (fun a' _ => by
        by_cases h : projAct q a' = a <;> simp [h, sA.nonneg a'])
      sum_one := by
        rw [Finset.sum_comm]
        calc
          ∑ a' : Fin Tplus.A, ∑ a : Fin ρ.A, (if projAct q a' = a then sA.probs a' else 0)
              = ∑ a' : Fin Tplus.A, sA.probs a' := Finset.sum_congr rfl (fun a' _ => by simp)
          _ = 1 := sA.sum_one }
  let dec : JDecoder ρ b.1 := fun q i => pullSimplex (q i) (decPlus q i)
  have hQne : (Finset.univ : Finset (Fin b.1 → Fin ρ.Q)).Nonempty :=
    ⟨fun _ => ⟨0, ρ.hQ⟩, Finset.mem_univ _⟩
  let l : Word ρ.X b.1 → ℝ := fun x =>
    Finset.univ.sup' hQne (fun q : Fin b.1 → Fin ρ.Q =>
      ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec q i).probs a * (ρ.c (x i) (q i) a : ℝ))
  have hl_uv : IsUpperVector ρ b l := by
    refine isUpperVector_of_jdecoder_bound ρ b dec l ?_ ?_ ?_
    · intro x
      let q0 : Fin b.1 → Fin ρ.Q := fun _ => ⟨0, ρ.hQ⟩
      have h0 : 0 ≤ ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec q0 i).probs a * (ρ.c (x i) (q0 i) a : ℝ) :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ =>
          mul_nonneg ((dec q0 i).nonneg a) (Rat.cast_nonneg.mpr (ρ.h_bounds _ _ _).1)))
      exact le_trans h0 (Finset.le_sup' (fun q : Fin b.1 → Fin ρ.Q =>
        ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec q i).probs a * (ρ.c (x i) (q i) a : ℝ))
        (Finset.mem_univ q0))
    · intro x
      refine Finset.sup'_le hQne _ (fun q _ => ?_)
      calc
        ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec q i).probs a * (ρ.c (x i) (q i) a : ℝ)
            ≤ ∑ _i : Fin b.1, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
              calc
                ∑ a : Fin ρ.A, (dec q i).probs a * (ρ.c (x i) (q i) a : ℝ)
                    ≤ ∑ a : Fin ρ.A, (dec q i).probs a * 1 := Finset.sum_le_sum (fun a _ =>
                      mul_le_mul_of_nonneg_left (by exact_mod_cast (ρ.h_bounds _ _ _).2)
                        ((dec q i).nonneg a))
                _ = 1 := by simpa using (dec q i).sum_one)
        _ = (b.1 : ℝ) := by simp
    · intro x q
      exact Finset.le_sup' (fun q' : Fin b.1 → Fin ρ.Q =>
        ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec q' i).probs a * (ρ.c (x i) (q' i) a : ℝ))
        (Finset.mem_univ q)
  have hsum_Pplus :
      ∑ w : Word Tplus.X b.1, Pplus w * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus w) =
        ∑ x : Word ρ.X b.1, PStar x * (((N : ℝ) ^ b.1)⁻¹ *
          ∑ u : Fin b.1 → Fin N,
            (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u))) := by
    dsimp [Pplus]
    have hterm : ∀ w : Word Tplus.X b.1,
        (∑ x : Word ρ.X b.1, ∑ u : Fin b.1 → Fin N,
          if liftWord x u = w then PStar x * ((N : ℝ) ^ b.1)⁻¹ else 0) *
            (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus w) =
        ∑ x : Word ρ.X b.1, ∑ u : Fin b.1 → Fin N,
          if liftWord x u = w then
            PStar x * ((N : ℝ) ^ b.1)⁻¹ * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus w)
          else 0 := by
      intro w
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => by by_cases h : liftWord x u = w <;> simp [h])
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∑ u : Fin b.1 → Fin N, ∑ w : Word Tplus.X b.1,
        (if liftWord x u = w then
          PStar x * ((N : ℝ) ^ b.1)⁻¹ * (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus w)
        else 0) =
        ∑ u : Fin b.1 → Fin N, PStar x * ((N : ℝ) ^ b.1)⁻¹ *
          (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u)) :=
      Finset.sum_congr rfl (fun u _ => by simp)
    rw [hinner, ← Finset.mul_sum]
    exact mul_assoc _ _ _
  have hper_x : ∀ x : Word ρ.X b.1,
      ((N : ℝ) ^ b.1)⁻¹ * ∑ u : Fin b.1 → Fin N,
          (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u)) ≤
        (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * (2 : ℝ) ^ (-s * l x) := by
    intro x
    obtain ⟨qStar, _, hqStar⟩ := Finset.exists_mem_eq_sup' hQne (fun q : Fin b.1 → Fin ρ.Q =>
      ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec q i).probs a * (ρ.c (x i) (q i) a : ℝ))
    have hl_eq : l x = ∑ i : Fin b.1, ∑ a' : Fin Tplus.A,
        (decPlus qStar i).probs a' * (ρ.c (x i) (qStar i) (projAct (qStar i) a') : ℝ) := by
      have hl_q : l x =
          ∑ i : Fin b.1, ∑ a : Fin ρ.A, (dec qStar i).probs a * (ρ.c (x i) (qStar i) a : ℝ) :=
        hqStar
      rw [hl_q]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [dec, pullSimplex]
      have hterm : ∀ a : Fin ρ.A,
          (∑ a' : Fin Tplus.A, if projAct (qStar i) a' = a then
            (decPlus qStar i).probs a' else 0) * (ρ.c (x i) (qStar i) a : ℝ) =
          ∑ a' : Fin Tplus.A,
            if projAct (qStar i) a' = a then
              (decPlus qStar i).probs a' * (ρ.c (x i) (qStar i) a : ℝ) else 0 := by
        intro a
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a' _ => by
          by_cases h : projAct (qStar i) a' = a <;> simp [h])
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a' _ => by simp)
    let δ : Fin b.1 → Fin Tplus.A → Fin N → ℝ := fun i a' u_i =>
      (Tplus.c (liveLetter ρ.X N Y (x i) u_i) (qStar i) a' : ℝ) / ((H : ℝ) - (L : ℝ)) -
        (P : ℝ) - (ρ.c (x i) (qStar i) (projAct (qStar i) a') : ℝ)
    have hlPlus_diff : ∀ u : Fin b.1 → Fin N,
        (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u)) ≤
          (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * (2 : ℝ) ^ (-s * l x) *
            ∏ i : Fin b.1, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
              (decPlus qStar i).probs a' * δ i a' (u i)) := by
      intro u
      have hcost := hdecPlus (liftWord x u) qStar
      have hexp_diff :
          -(s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u) ≤
            (-s * (b.1 : ℝ) * (P : ℝ)) + (-s * l x) +
              ∑ i : Fin b.1, (-s * ∑ a' : Fin Tplus.A,
                (decPlus qStar i).probs a' * δ i a' (u i)) := by
        have hP_cast : (P : ℝ) = (L : ℝ) / ((H : ℝ) - (L : ℝ)) := by
          dsimp [P]; push_cast; rfl
        have hsum_δ :
            ∑ i : Fin b.1, ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * δ i a' (u i) =
              (∑ i : Fin b.1, ∑ a' : Fin Tplus.A,
                (decPlus qStar i).probs a' *
                  (Tplus.c (liveLetter ρ.X N Y (x i) (u i)) (qStar i) a' : ℝ)) /
                ((H : ℝ) - (L : ℝ)) - (b.1 : ℝ) * (P : ℝ) - l x := by
          have h1 : ∀ i : Fin b.1,
              ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * δ i a' (u i) =
              (∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' *
                (Tplus.c (liveLetter ρ.X N Y (x i) (u i)) (qStar i) a' : ℝ)) /
                ((H : ℝ) - (L : ℝ)) - (P : ℝ) -
              ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' *
                (ρ.c (x i) (qStar i) (projAct (qStar i) a') : ℝ) := by
            intro i
            have hterm : ∀ a' : Fin Tplus.A,
                (decPlus qStar i).probs a' * δ i a' (u i) =
                ((decPlus qStar i).probs a' *
                  (Tplus.c (liveLetter ρ.X N Y (x i) (u i)) (qStar i) a' : ℝ)) *
                  ((H : ℝ) - (L : ℝ))⁻¹ -
                (decPlus qStar i).probs a' * (P : ℝ) -
                (decPlus qStar i).probs a' *
                  (ρ.c (x i) (qStar i) (projAct (qStar i) a') : ℝ) := fun a' => by
              dsimp [δ]; rw [div_eq_mul_inv]; ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
              (decPlus qStar i).sum_one, one_mul, ← div_eq_mul_inv]
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            div_eq_mul_inv]
          rw [← Finset.sum_mul, hl_eq]
        have hcost_div :
            (∑ i : Fin b.1, ∑ a' : Fin Tplus.A,
              (decPlus qStar i).probs a' *
                (Tplus.c (liveLetter ρ.X N Y (x i) (u i)) (qStar i) a' : ℝ)) /
              ((H : ℝ) - (L : ℝ)) ≤
            lPlus (liftWord x u) / ((H : ℝ) - (L : ℝ)) :=
          div_le_div_of_nonneg_right hcost hHL_pos.le
        have hsum_δ_le :
            ∑ i : Fin b.1, ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * δ i a' (u i) ≤
              lPlus (liftWord x u) / ((H : ℝ) - (L : ℝ)) - (b.1 : ℝ) * (P : ℝ) - l x := by
          linarith
        have hmul_s := mul_le_mul_of_nonneg_left hsum_δ_le hs0
        rw [Finset.mul_sum] at hmul_s
        have hl_div : s * (lPlus (liftWord x u) / ((H : ℝ) - (L : ℝ))) =
            (s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u) := by ring
        have hsum_neg :
            ∑ i : Fin b.1, -s * ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * δ i a' (u i) =
              -(∑ i : Fin b.1,
                s * ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * δ i a' (u i)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => neg_mul _ _)
        rw [hsum_neg]
        linarith
      have hpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_diff
      refine le_trans hpow_le ?_
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_sum_of_pos (by norm_num)]
    have hprod_avg_le1 :
        ((N : ℝ) ^ b.1)⁻¹ * ∑ u : Fin b.1 → Fin N,
          ∏ i : Fin b.1, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
            (decPlus qStar i).probs a' * δ i a' (u i)) ≤ 1 := by
      have hfactor_le1 : ∀ i : Fin b.1,
          (N : ℝ)⁻¹ * ∑ u_i : Fin N,
            (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
              (decPlus qStar i).probs a' * δ i a' u_i) ≤ 1 := by
        intro i
        have hjensen : ∀ u_i : Fin N,
            (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * δ i a' u_i) ≤
              ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * (2 : ℝ) ^ (-s * δ i a' u_i) :=
          fun u_i => exp_two_convex_sum (decPlus qStar i).probs (fun a' => δ i a' u_i)
            (isProbDist_of_simplex (decPlus qStar i)) s
        have hswap_a' :
            (N : ℝ)⁻¹ * ∑ u_i : Fin N,
                ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * (2 : ℝ) ^ (-s * δ i a' u_i) =
              ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' *
                ((N : ℝ)⁻¹ * ∑ u_i : Fin N, (2 : ℝ) ^ (-s * δ i a' u_i)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a' _ => ?_)
          rw [← Finset.mul_sum]
          ring_nf
        have h_each_a' : ∀ a' : Fin Tplus.A,
            (N : ℝ)⁻¹ * ∑ u_i : Fin N, (2 : ℝ) ^ (-s * δ i a' u_i) ≤ 1 := by
          intro a'
          dsimp [δ, Tplus, metricExtensionTable, liveLetter, projAct, metricExtPairDist]
          simp only [Equiv.symm_apply_apply]
          rcases h_a' : (extEquiv ρ.X N Y).symm a' with ⟨x₀, u₀⟩ | y
          · by_cases hx : x₀ = x i
            · subst hx
              have hterm_u : ∀ u_i : Fin N,
                  (2 : ℝ) ^ (-s *
                    ((if (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) = Sum.inl (x i, u₀)
                      then (0 : ℚ) else H) / ((H : ℝ) - (L : ℝ)) -
                      (P : ℝ) - (ρ.c (x i) (qStar i) (ρ.h_row_min (x i) (qStar i)).choose : ℝ))) =
                  if u_i = u₀ then (2 : ℝ) ^ (s * (P : ℝ)) else (2 : ℝ) ^ (-s) := by
                intro u_i
                have hc0 : ρ.c (x i) (qStar i) (ρ.h_row_min (x i) (qStar i)).choose = 0 :=
                  (ρ.h_row_min (x i) (qStar i)).choose_spec
                rw [hc0, Rat.cast_zero, sub_zero]
                by_cases hu : u_i = u₀
                · subst hu
                  simp only [↓reduceIte, Rat.cast_zero, zero_div, zero_sub]
                  congr 1; ring
                · have hne : (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) ≠
                      Sum.inl (x i, u₀) := by
                    intro h; exact hu (Prod.ext_iff.mp (Sum.inl.inj h)).2
                  simp only [hu, hne, ↓reduceIte]
                  have hPH : ((H : ℝ) / ((H : ℝ) - (L : ℝ))) - (P : ℝ) = 1 := by
                    dsimp [P]; push_cast; field [hHL_pos.ne']
                  rw [hPH, mul_one]
              have hsum_u :
                  (N : ℝ)⁻¹ * ∑ u_i : Fin N,
                    (if u_i = u₀ then (2 : ℝ) ^ (s * (P : ℝ)) else (2 : ℝ) ^ (-s)) =
                    (1 / (N : ℝ)) * (2 : ℝ) ^ (s * (P : ℝ)) +
                      (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-s) := by
                have hsplit : ∀ u_i : Fin N,
                    (if u_i = u₀ then (2 : ℝ) ^ (s * (P : ℝ)) else (2 : ℝ) ^ (-s)) =
                      (2 : ℝ) ^ (-s) +
                        (if u_i = u₀ then (2 : ℝ) ^ (s * (P : ℝ)) - (2 : ℝ) ^ (-s) else 0) := by
                  intro u_i
                  by_cases hu : u_i = u₀ <;> simp [hu]
                simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
                  nsmul_eq_mul, Finset.sum_ite_eq']
                simp only [Finset.mem_univ, ↓reduceIte]
                field [hN_pos.ne']
              have hsum_eq :
                  ∑ u_i : Fin N, (2 : ℝ) ^ (-s *
                    ((if (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) = Sum.inl (x i, u₀)
                      then (0 : ℚ) else H) / ((H : ℝ) - (L : ℝ)) -
                      (P : ℝ) - (ρ.c (x i) (qStar i) (ρ.h_row_min (x i) (qStar i)).choose : ℝ))) =
                  ∑ u_i : Fin N, (if u_i = u₀ then (2 : ℝ) ^ (s * (P : ℝ)) else (2 : ℝ) ^ (-s)) :=
                Finset.sum_congr rfl (fun u_i _ => hterm_u u_i)
              rw [hsum_eq, hsum_u]
              exact h21_s
            · have hterm_le : ∀ u_i : Fin N,
                  (2 : ℝ) ^ (-s *
                    ((if (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) = Sum.inl (x₀, u₀)
                      then (0 : ℚ) else H) / ((H : ℝ) - (L : ℝ)) -
                      (P : ℝ) - (ρ.c (x i) (qStar i) (ρ.h_row_min x₀ (qStar i)).choose : ℝ))) ≤
                    1 := by
                intro u_i
                have hne : (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) ≠ Sum.inl (x₀, u₀) := by
                  intro h; exact hx (Prod.ext_iff.mp (Sum.inl.inj h)).1.symm
                simp only [hne, ↓reduceIte]
                refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
                have hPH : ((H : ℝ) / ((H : ℝ) - (L : ℝ))) - (P : ℝ) = 1 := by
                  dsimp [P]; push_cast; field [hHL_pos.ne']
                have hc_le1 : (ρ.c (x i) (qStar i) (ρ.h_row_min x₀ (qStar i)).choose : ℝ) ≤ 1 := by
                  exact_mod_cast (ρ.h_bounds _ _ _).2
                rw [hPH]
                exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (by linarith)
              calc
                (N : ℝ)⁻¹ * ∑ u_i : Fin N, _ ≤ (N : ℝ)⁻¹ * ∑ _u_i : Fin N, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u_i _ => hterm_le u_i))
                    (inv_nonneg.mpr hN_pos.le)
                _ = 1 := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
                    inv_mul_cancel₀ hN_pos.ne']
          · have hterm_eq1 : ∀ u_i : Fin N,
                (2 : ℝ) ^ (-s *
                  ((if (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) = Sum.inr y
                    then (0 : ℚ) else L + (H - L) * ρ.c (x i) (qStar i) (π y)) /
                    ((H : ℝ) - (L : ℝ)) -
                    (P : ℝ) - (ρ.c (x i) (qStar i) (π y) : ℝ))) = 1 := by
              intro u_i
              have hne : (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) ≠ Sum.inr y := by
                intro h; cases h
              simp only [hne, ↓reduceIte]
              have hzero :
                  ((L + (H - L) * ρ.c (x i) (qStar i) (π y) : ℚ) : ℝ) /
                    ((H : ℝ) - (L : ℝ)) - (P : ℝ) - (ρ.c (x i) (qStar i) (π y) : ℝ) = 0 := by
                dsimp [P]; push_cast; field [hHL_pos.ne']
              rw [hzero, mul_zero, Real.rpow_zero]
            have hsum_eq :
                ∑ u_i : Fin N, (2 : ℝ) ^ (-s *
                  ((if (Sum.inl (x i, u_i) : (Fin ρ.X × Fin N) ⊕ Fin Y) = Sum.inr y
                    then (0 : ℚ) else L + (H - L) * ρ.c (x i) (qStar i) (π y)) /
                    ((H : ℝ) - (L : ℝ)) -
                    (P : ℝ) - (ρ.c (x i) (qStar i) (π y) : ℝ))) = (N : ℝ) := by
              calc
                ∑ u_i : Fin N, _ = ∑ _u_i : Fin N, (1 : ℝ) :=
                  Finset.sum_congr rfl (fun u_i _ => hterm_eq1 u_i)
                _ = (N : ℝ) := by simp
            rw [hsum_eq, inv_mul_cancel₀ hN_pos.ne']
        calc
          (N : ℝ)⁻¹ * ∑ u_i : Fin N, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
              (decPlus qStar i).probs a' * δ i a' u_i)
              ≤ (N : ℝ)⁻¹ * ∑ u_i : Fin N, ∑ a' : Fin Tplus.A,
                  (decPlus qStar i).probs a' * (2 : ℝ) ^ (-s * δ i a' u_i) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u_i _ => hjensen u_i))
                  (inv_nonneg.mpr hN_pos.le)
          _ = ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' *
                ((N : ℝ)⁻¹ * ∑ u_i : Fin N, (2 : ℝ) ^ (-s * δ i a' u_i)) := hswap_a'
          _ ≤ ∑ a' : Fin Tplus.A, (decPlus qStar i).probs a' * 1 :=
                Finset.sum_le_sum (fun a' _ =>
                  mul_le_mul_of_nonneg_left (h_each_a' a') ((decPlus qStar i).nonneg a'))
          _ = 1 := by simpa using (decPlus qStar i).sum_one
      calc
        ((N : ℝ) ^ b.1)⁻¹ * ∑ u : Fin b.1 → Fin N,
            ∏ i : Fin b.1, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
              (decPlus qStar i).probs a' * δ i a' (u i))
            = (∏ _i : Fin b.1, (N : ℝ)⁻¹) *
                ∏ i : Fin b.1, ∑ u_i : Fin N, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
                  (decPlus qStar i).probs a' * δ i a' u_i) := by
              rw [Finset.prod_const, Finset.card_fin, ← inv_pow]
              congr 1
              exact (Fintype.prod_sum (fun i u_i => (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
                (decPlus qStar i).probs a' * δ i a' u_i))).symm
        _ = ∏ i : Fin b.1, ((N : ℝ)⁻¹ * ∑ u_i : Fin N, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
              (decPlus qStar i).probs a' * δ i a' u_i)) := by rw [← Finset.prod_mul_distrib]
        _ ≤ 1 := Finset.prod_le_one₀ (fun i _ =>
              mul_nonneg (inv_nonneg.mpr hN_pos.le)
                (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (by norm_num) _)))
              (fun i _ => hfactor_le1 i)
    calc
      ((N : ℝ) ^ b.1)⁻¹ * ∑ u : Fin b.1 → Fin N,
          (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u))
          ≤ ((N : ℝ) ^ b.1)⁻¹ * ∑ u : Fin b.1 → Fin N,
              ((2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * (2 : ℝ) ^ (-s * l x) *
                ∏ i : Fin b.1, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
                  (decPlus qStar i).probs a' * δ i a' (u i))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => hlPlus_diff u))
              (inv_nonneg.mpr (pow_nonneg hN_pos.le _))
      _ = (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * (2 : ℝ) ^ (-s * l x) *
            (((N : ℝ) ^ b.1)⁻¹ * ∑ u : Fin b.1 → Fin N,
              ∏ i : Fin b.1, (2 : ℝ) ^ (-s * ∑ a' : Fin Tplus.A,
                (decPlus qStar i).probs a' * δ i a' (u i))) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * (2 : ℝ) ^ (-s * l x) * 1 :=
            mul_le_mul_of_nonneg_left hprod_avg_le1 (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (by norm_num) _))
      _ = (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * (2 : ℝ) ^ (-s * l x) := mul_one _
  have hsup_old : ∑ x : Word ρ.X b.1, PStar x * (2 : ℝ) ^ (-s * l x) ≤ V_b ρ b s := by
    rw [← hPStar_eq]
    refine le_csSup ⟨1, ?_⟩ ⟨l, hl_uv, rfl⟩
    rintro w ⟨l', hl', rfl⟩
    calc
      ∑ x, PStar x * (2 : ℝ) ^ (-s * l' x) ≤ ∑ x, PStar x * 1 := Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (hl'.1 x))) (hPStar.1 x))
      _ = 1 := by simpa using hPStar.2
  rw [hsum_Pplus]
  calc
    ∑ x : Word ρ.X b.1, PStar x * (((N : ℝ) ^ b.1)⁻¹ * ∑ u : Fin b.1 → Fin N,
        (2 : ℝ) ^ (-(s / ((H : ℝ) - (L : ℝ))) * lPlus (liftWord x u)))
        ≤ ∑ x : Word ρ.X b.1,
            PStar x * ((2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * (2 : ℝ) ^ (-s * l x)) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hper_x x) (hPStar.1 x))
    _ = (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * ∑ x : Word ρ.X b.1, PStar x * (2 : ℝ) ^ (-s * l x) :=
          by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) * V_b ρ b s :=
          mul_le_mul_of_nonneg_left hsup_old (Real.rpow_nonneg (by norm_num) _)

/-- Moment transfer theorem (`Theorem Metr`, §21.1): under `(21.1)` and `S * d' ≥ log2 |X|`,
    `R_b(T⁺, b, D') = R_b(ρ, b, d')` and `R_J(T⁺, D') = R_J(ρ, d')`, `R_C(T⁺, D') = R_C(ρ, d')`
    simultaneously for all `D' = L + (H - L) * d'` with `0 < d' ≤ 1` and `S * d' ≥ log2 |X|`. -/
theorem metric_extension_moment_transfer (ρ : LossTable) (L H : ℚ) (N Y : ℕ)
    (π : Fin Y → Fin ρ.A) (hπ : Function.Surjective π)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (hN2 : 2 ≤ N) (hY : ρ.A + 1 ≤ Y)
    (S : ℝ) (hS0 : 0 ≤ S)
    (h21_1 : 1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * (2 : ℝ) ^ (-S * ((L / (H - L) : ℚ) + 1)) ≤
      (2 : ℝ) ^ (-S * (L / (H - L) : ℚ)))
    (d' : ℚ) (hd'0 : 0 < d') (hd'1 : d' ≤ 1)
    (hS_log : log2 (ρ.X : ℝ) ≤ S * (d' : ℝ)) :
    let Tplus := metricExtensionTable ρ L H N Y π hL0 hLH hH2L hH1 hN2
    let D' : ℚ := L + (H - L) * d'
    have hD'0 : 0 ≤ D' := by nlinarith [hL0, hLH, hd'0]
    (∀ b : ℕ+, R_b Tplus.toLossTable b D' = R_b ρ b d') ∧
    R_J Tplus.toLossTable D' hD'0 = R_J ρ d' hd'0.le ∧
    R_C Tplus.toLossTable D' hD'0 = R_C ρ d' hd'0.le ∧
    R_L Tplus.toLossTable D' hD'0 = R_L ρ d' hd'0.le := by
  intro Tplus D' hD'0
  let _ := hY
  have hHL_pos : (0 : ℝ) < (H : ℝ) - (L : ℝ) := by exact_mod_cast sub_pos.mpr hLH
  have hD'1 : D' ≤ 1 := by
    dsimp [D']
    nlinarith [hLH, hd'1, hH1]
  let P : ℚ := L / (H - L)
  have hD'_eq : (D' : ℝ) = ((H : ℝ) - (L : ℝ)) * ((P : ℝ) + (d' : ℝ)) := by
    dsimp [D', P]
    push_cast
    field [hHL_pos.ne']
  have hRb_eq : ∀ b : ℕ+, R_b Tplus.toLossTable b D' = R_b ρ b d' := by
    intro b
    have h1 : R_b Tplus.toLossTable b D' ≤ R_b ρ b d' := by
      refine csSup_le (R_b_set_nonempty Tplus.toLossTable b D') ?_
      rintro v ⟨s_norm, hs_norm, rfl⟩
      let s : ℝ := s_norm * ((H : ℝ) - (L : ℝ))
      have hs0 : 0 ≤ s := mul_nonneg hs_norm hHL_pos.le
      have hs_div : s / ((H : ℝ) - (L : ℝ)) = s_norm := by
        dsimp [s]
        field_simp [hHL_pos.ne']
      have hV_ge := metric_extension_V_b_ge ρ L H N Y π hπ hL0 hLH hH2L hH1 hN2 b hs0
      rw [hs_div] at hV_ge
      have hV_pos : 0 < V_b ρ b s := V_b_pos ρ b hs0
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hlog := log2_le_log2 (mul_pos h2_pos hV_pos) hV_ge
      rw [log2_mul_add h2_pos hV_pos, log2_two_rpow] at hlog
      have hC_le : C_b Tplus.toLossTable b s_norm ≤ s * (b.1 : ℝ) * (P : ℝ) + C_b ρ b s := by
        unfold C_b
        linarith
      have hsub_eq : s_norm * (b.1 : ℝ) * (D' : ℝ) =
          s * (b.1 : ℝ) * (P : ℝ) + s * (b.1 : ℝ) * (d' : ℝ) := by
        rw [hD'_eq]
        dsimp [s]
        ring
      have hmem := le_csSup (R_b_set_bddAbove ρ b hd'0.le) ⟨s, hs0, rfl⟩
      change C_b ρ b s - s * (b.1 : ℝ) * (d' : ℝ) ≤ R_b ρ b d' at hmem
      linarith
    have h2 : R_b ρ b d' ≤ R_b Tplus.toLossTable b D' := by
      refine csSup_le (R_b_set_nonempty ρ b d') ?_
      rintro v ⟨s, hs0, rfl⟩
      by_cases hsS : s ≤ S
      · let s_norm : ℝ := s / ((H : ℝ) - (L : ℝ))
        have hs_norm0 : 0 ≤ s_norm := div_nonneg hs0 hHL_pos.le
        have hV_eq := metric_extension_V_b_eq ρ L H N Y π hπ hL0 hLH hH2L hH1 hN2 S hS0
          h21_1 b hs0 hsS
        have hV_pos : 0 < V_b ρ b s := V_b_pos ρ b hs0
        have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-s * (b.1 : ℝ) * (P : ℝ)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have hC_eq : C_b Tplus.toLossTable b s_norm = s * (b.1 : ℝ) * (P : ℝ) + C_b ρ b s := by
          unfold C_b
          change -log2 (V_b Tplus.toLossTable b (s / ((H : ℝ) - (L : ℝ)))) = _
          rw [hV_eq, log2_mul_add h2_pos hV_pos, log2_two_rpow]
          ring
        have hsub_eq : s_norm * (b.1 : ℝ) * (D' : ℝ) =
            s * (b.1 : ℝ) * (P : ℝ) + s * (b.1 : ℝ) * (d' : ℝ) := by
          rw [hD'_eq]
          dsimp [s_norm]
          field [hHL_pos.ne']
        have hmem := le_csSup (R_b_set_bddAbove Tplus.toLossTable b hD'0) ⟨s_norm, hs_norm0, rfl⟩
        change C_b Tplus.toLossTable b s_norm - s_norm * (b.1 : ℝ) * (D' : ℝ) ≤
          R_b Tplus.toLossTable b D' at hmem
        linarith
      · have hS_lt : S < s := not_le.mp hsS
        have hC_le := C_b_le ρ b hs0
        have hd'_pos : (0 : ℝ) < (d' : ℝ) := Rat.cast_pos.mpr hd'0
        have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
        have hle_zero : C_b ρ b s - s * (b.1 : ℝ) * (d' : ℝ) ≤ 0 := by
          have h1' : (b.1 : ℝ) * log2 (ρ.X : ℝ) ≤ (b.1 : ℝ) * (S * (d' : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_log hb_pos.le
          have h2' : (b.1 : ℝ) * (S * (d' : ℝ)) ≤ s * (b.1 : ℝ) * (d' : ℝ) := by
            have : (b.1 : ℝ) * (S * (d' : ℝ)) = S * ((b.1 : ℝ) * (d' : ℝ)) := by ring
            have : s * (b.1 : ℝ) * (d' : ℝ) = s * ((b.1 : ℝ) * (d' : ℝ)) := by ring
            nlinarith [hS_lt, mul_pos hb_pos hd'_pos]
          linarith
        exact le_trans hle_zero (R_b_nonneg Tplus.toLossTable b D' hD'0)
    exact le_antisymm h1 h2
  obtain ⟨hRC_plus, hRL_plus, hRJ_plus⟩ :=
    operational_bridge_R_C_eq_R_L_eq_R_1 Tplus.toLossTable D' hD'0 hD'1
  obtain ⟨hRC_old, hRL_old, hRJ_old⟩ :=
    operational_bridge_R_C_eq_R_L_eq_R_1 ρ d' hd'0.le hd'1
  have hRJ_eq : R_J Tplus.toLossTable D' hD'0 = R_J ρ d' hd'0.le := by
    rw [hRJ_plus, hRJ_old]
    congr 1
    funext b
    rw [hRb_eq b]
  have hRL_eq : R_L Tplus.toLossTable D' hD'0 = R_L ρ d' hd'0.le := by
    rw [hRL_plus, hRL_old, hRb_eq 1]
  have hRC_eq : R_C Tplus.toLossTable D' hD'0 = R_C ρ d' hd'0.le := by
    rw [hRC_plus, hRC_old, hRL_eq]
  exact ⟨hRb_eq, hRJ_eq, hRC_eq, hRL_eq⟩

end MetricExtension

/-! ## Section 4: Prescribed-Band Dichotomy (§12 vs. §21.2) -/

section PrescribedBandwidth

/-- Cyclic addition on `Fin M`. -/
def cycAdd {M : ℕ} (hM : 0 < M) (c x : Fin M) : Fin M :=
  ⟨(c.1 + x.1) % M, Nat.mod_lt _ hM⟩

/-- Cyclic subtraction on `Fin M`. -/
def cycSub {M : ℕ} (hM : 0 < M) (x y : Fin M) : Fin M :=
  ⟨(x.1 + M - y.1) % M, Nat.mod_lt _ hM⟩

/-- Cyclic negation on `Fin M`. -/
def cycNeg {M : ℕ} (hM : 0 < M) (x : Fin M) : Fin M :=
  ⟨(M - x.1) % M, Nat.mod_lt _ hM⟩

lemma cycSub_self {M : ℕ} (hM : 0 < M) (x : Fin M) : cycSub hM x x = ⟨0, hM⟩ := by
  ext
  dsimp [cycSub]
  have : x.1 + M - x.1 = M := by omega
  rw [this, Nat.mod_self]

lemma cycNeg_cycSub {M : ℕ} (hM : 0 < M) (x y : Fin M) :
    cycNeg hM (cycSub hM x y) = cycSub hM y x := by
  ext
  dsimp [cycNeg, cycSub]
  by_cases hxy : y.1 ≤ x.1
  · have h1 : x.1 + M - y.1 = M + (x.1 - y.1) := by omega
    have hlt : x.1 - y.1 < M := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    have h2 : M - (x.1 - y.1) = y.1 + M - x.1 := by omega
    rw [h2]
  · have hlt : x.1 + M - y.1 < M := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : M - (x.1 + M - y.1) = y.1 - x.1 := by omega
    have h3 : y.1 + M - x.1 = M + (y.1 - x.1) := by omega
    rw [h2, h3, Nat.add_mod_left]

lemma cycSub_cycAdd {M : ℕ} (hM : 0 < M) (c x y : Fin M) :
    cycSub hM (cycAdd hM c x) (cycAdd hM c y) = cycSub hM x y := by
  ext
  dsimp [cycSub, cycAdd]
  have hx : x.1 < M := x.2
  have hy : y.1 < M := y.2
  have hc : c.1 < M := c.2
  by_cases h1 : c.1 + x.1 < M <;> by_cases h2 : c.1 + y.1 < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    congr 1; omega
  · have h2' : (c.1 + y.1) % M = c.1 + y.1 - M := by
      calc (c.1 + y.1) % M
        _ = (M + (c.1 + y.1 - M)) % M := by congr 1; omega
        _ = (c.1 + y.1 - M) % M := Nat.add_mod_left _ _
        _ = c.1 + y.1 - M := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt h1, h2']
    have heq : (c.1 + x.1 + M - (c.1 + y.1 - M)) = M + (x.1 + M - y.1) := by omega
    conv_lhs => rw [heq, Nat.add_mod_left]
  · have h1' : (c.1 + x.1) % M = c.1 + x.1 - M := by
      calc (c.1 + x.1) % M
        _ = (M + (c.1 + x.1 - M)) % M := by congr 1; omega
        _ = (c.1 + x.1 - M) % M := Nat.add_mod_left _ _
        _ = c.1 + x.1 - M := Nat.mod_eq_of_lt (by omega)
    rw [h1', Nat.mod_eq_of_lt h2]
    by_cases hxy : x.1 ≤ y.1
    · omega
    · have heq : c.1 + x.1 - M + M - (c.1 + y.1) = x.1 - y.1 := by omega
      have heq2 : x.1 + M - y.1 = M + (x.1 - y.1) := by omega
      conv_lhs => rw [heq]
      conv_rhs => rw [heq2, Nat.add_mod_left]
  · have h1' : (c.1 + x.1) % M = c.1 + x.1 - M := by
      calc (c.1 + x.1) % M
        _ = (M + (c.1 + x.1 - M)) % M := by congr 1; omega
        _ = (c.1 + x.1 - M) % M := Nat.add_mod_left _ _
        _ = c.1 + x.1 - M := Nat.mod_eq_of_lt (by omega)
    have h2' : (c.1 + y.1) % M = c.1 + y.1 - M := by
      calc (c.1 + y.1) % M
        _ = (M + (c.1 + y.1 - M)) % M := by congr 1; omega
        _ = (c.1 + y.1 - M) % M := Nat.add_mod_left _ _
        _ = c.1 + y.1 - M := Nat.mod_eq_of_lt (by omega)
    rw [h1', h2']
    congr 1; omega

lemma cycSub_proj_cycAdd {h J : ℕ} (c x y : Fin (2 ^ (h + J))) :
    let M := 2 ^ h
    have hM : 0 < M := pow_pos (by decide) h
    have hHJ : 0 < 2 ^ (h + J) := pow_pos (by decide) (h + J)
    let proj : Fin (2 ^ (h + J)) → Fin M := fun z => ⟨z.1 % M, Nat.mod_lt _ hM⟩
    cycSub hM (proj (cycAdd hHJ c x)) (proj (cycAdd hHJ c y)) = cycSub hM (proj x) (proj y) := by
  intro M hM hHJ proj
  have hdvd : M ∣ 2 ^ (h + J) := by
    dsimp [M]
    rw [pow_add]
    exact dvd_mul_right _ _
  have hproj_add : ∀ z : Fin (2 ^ (h + J)),
      proj (cycAdd hHJ c z) = cycAdd hM (proj c) (proj z) := by
    intro z
    ext
    dsimp [proj, cycAdd]
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
  rw [hproj_add x, hproj_add y]
  exact cycSub_cycAdd hM (proj c) (proj x) (proj y)

/-- Sparse cyclic equal-endpoint metric class (§12): order `2^t` cyclic alphabet, off-diagonal
    distances in `(1/2 - η, 1/2 + η)`, each question charges only two distinct endpoints equally. -/
def IsSparseCyclicMetric12 (t : ℕ) (η : ℚ) (T : LossTable) : Prop :=
  1 ≤ t ∧ 0 < η ∧ η ≤ 1 / 8 ∧ T.X = 2 ^ t ∧ T.A = 2 ∧
  ∃ dist : Fin T.X → Fin T.X → ℚ,
    (∀ x, dist x x = 0) ∧
    (∀ x y, dist x y = dist y x) ∧
    (∀ x y z, dist x z ≤ dist x y + dist y z) ∧
    (∀ c x y, dist (cycAdd T.hX c x) (cycAdd T.hX c y) = dist x y) ∧
    (∀ x y, x ≠ y → 1 / 2 - η < dist x y ∧ dist x y < 1 / 2 + η) ∧
    (∀ q : Fin T.Q, ∃ u v : Fin T.X, u ≠ v ∧
      ∀ a0 a1 : Fin T.A, a0.1 = 0 → a1.1 = 1 →
        (∀ x : Fin T.X, T.c x q a0 = if x = u then dist u v else 0) ∧
        (∀ x : Fin T.X, T.c x q a1 = if x = v then dist u v else 0))

/-- Bounded-band side of §12 at `D = 1/4`: when `t * η(t) ≤ B`, exact time-sharing fraction
    `2 * η(t) / (1 + 2 * η(t))` yields `R_J(T, 1/4) ≤ 2 * t * η(t) / (1 + 2 * η(t)) ≤ 2 * B`. -/
theorem sparse_cyclic_bounded_band_12 (η : ℕ → ℚ) (B : ℚ)
    (hband : ∀ t : ℕ, 1 ≤ t → 0 < η t ∧ η t ≤ 1 / 8 ∧ (t : ℚ) * η t ≤ B)
    (t : ℕ) (ht : 1 ≤ t) (T : LossTable) (hT : IsSparseCyclicMetric12 t (η t) T) :
    R_J T (1 / 4) (by norm_num) ≤
      2 * (t : ℝ) * (η t : ℝ) / (1 + 2 * (η t : ℝ)) ∧
    R_J T (1 / 4) (by norm_num) ≤ 2 * (B : ℝ) := by
  classical
  rcases hT with ⟨_, hη_pos, _, hX_eq, hA_eq, dist, _, _, _, _, hdist_band, hq_end⟩
  have hB_band := (hband t ht).2.2
  let D2 : ℚ := 1 / 4 + η t / 2
  have hD2_pos : 0 ≤ D2 := by dsimp [D2]; linarith
  have hR0 : R_J T 0 (le_refl 0) ≤ (t : ℝ) := by
    have hord := rate_ordering_and_fekete T 0 (le_refl 0) (by norm_num)
    have hlog : log2 (T.X : ℝ) = (t : ℝ) := by
      rw [hX_eq]
      have hcast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by push_cast; rfl
      rw [hcast, log2_pow_eq (by norm_num) t, log2_two, mul_one]
    linarith [hord.2.1, hord.2.2.1, hord.2.2.2]
  have hRD2 : R_J T D2 hD2_pos = 0 := by
    have hKJ1 : K_J T 1 D2 hD2_pos = 1 := by
      refine le_antisymm ?_ (K_J_ge_one T 1 D2 hD2_pos)
      let unif2 : Simplex T.A T.hA :=
        { probs := fun _ => (1 / 2 : ℝ)
          nonneg := fun _ => by norm_num
          sum_one := by
            let eA : Fin 2 ≃ Fin T.A :=
              { toFun := fun a => ⟨a.1, by omega⟩
                invFun := fun a => ⟨a.1, by omega⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Equiv.sum_comp eA, Fin.sum_univ_two]
            norm_num }
      have hfeas : HasJCoverSize T 1 D2 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ?_⟩
        refine ⟨fun _ _ => unif2, fun u _ q => ?_⟩
        obtain ⟨u0, v0, huv, hc⟩ := hq_end (q 0)
        obtain ⟨hc0, hc1⟩ := hc ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
        let eA : Fin 2 ≃ Fin T.A :=
          { toFun := fun a => ⟨a.1, by omega⟩
            invFun := fun a => ⟨a.1, by omega⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hsum_a : ∑ a : Fin T.A, unif2.probs a * (T.c (u 0) (q 0) a : ℝ) =
            (1 / 2 : ℝ) * (T.c (u 0) (q 0) ⟨0, by omega⟩ : ℝ) +
              (1 / 2 : ℝ) * (T.c (u 0) (q 0) ⟨1, by omega⟩ : ℝ) := by
          rw [← Equiv.sum_comp eA, Fin.sum_univ_two]
          rfl
        dsimp only
        change ∑ i : Fin 1, ∑ a : Fin T.A, unif2.probs a * (T.c (u i) (q i) a : ℝ) ≤
            (((1 : ℕ+) : ℕ) : ℝ) * (D2 : ℝ)
        rw [Fin.sum_univ_one, hsum_a]
        have hdist_ub : (dist u0 v0 : ℝ) ≤ (1 / 2 : ℝ) + (η t : ℝ) := by
          have h_r : (dist u0 v0 : ℝ) ≤ ((1 / 2 + η t : ℚ) : ℝ) :=
            Rat.cast_le.mpr (hdist_band u0 v0 huv).2.le
          push_cast at h_r
          exact h_r
        have hdist_nn : (0 : ℝ) ≤ (dist u0 v0 : ℝ) := by
          have : 0 < 1 / 2 - η t := by linarith
          exact_mod_cast (lt_trans this (hdist_band u0 v0 huv).1).le
        rw [hc0 (u 0), hc1 (u 0)]
        have hD2R : (((1 : ℕ+) : ℕ) : ℝ) * (D2 : ℝ) = 1 / 4 + (η t : ℝ) / 2 := by
          rw [show (((1 : ℕ+) : ℕ) : ℝ) = 1 from by
            exact_mod_cast (rfl : ((1 : ℕ+) : ℕ) = 1), one_mul]
          dsimp [D2]; push_cast; rfl
        rw [hD2R]
        by_cases hxu : u 0 = u0
        · subst hxu
          have hne : u 0 ≠ v0 := huv
          simp only [↓reduceIte, hne, Rat.cast_zero, mul_zero, add_zero]
          linarith
        · by_cases hxv : u 0 = v0
          · subst hxv
            simp only [hxu, ↓reduceIte, Rat.cast_zero, mul_zero, zero_add]
            linarith
          · simp only [hxu, hxv, ↓reduceIte, Rat.cast_zero, mul_zero, add_zero]
            linarith [(Rat.cast_nonneg (K := ℝ)).mpr hD2_pos]
      exact Nat.find_min' (exists_exact_J_cover T 1 D2 hD2_pos)
        ⟨Nat.one_le_pow 1 T.X T.hX, hfeas⟩
    have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J T b' D2 hD2_pos : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b' D2 hD2_pos))
          (Nat.cast_nonneg _)⟩
    have hle0 : R_J T D2 hD2_pos ≤ 0 := by
      unfold R_J
      have h1 := ciInf_le hbdd 1
      rw [hKJ1] at h1
      simp only [Nat.cast_one, log2_one, zero_div] at h1
      exact h1
    exact le_antisymm hle0 (R_J_nonneg T D2 hD2_pos)
  let lam : ℚ := (2 * η t) / (1 + 2 * η t)
  have hden_pos : 0 < 1 + 2 * η t := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hmix_eq : lam * 0 + (1 - lam) * D2 = 1 / 4 := by
    dsimp [lam, D2]
    field [hden_pos.ne']
  have hconv := R_J_time_sharing_convex T 0 D2 lam (le_refl 0) hD2_pos hlam0 hlam1
  have hcongr : ∀ {D₁ D₂ : ℚ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂), D₁ = D₂ →
      R_J T D₁ h1 = R_J T D₂ h2 := fun h1 h2 heq => by subst heq; rfl
  rw [hcongr _ (by norm_num) hmix_eq, hRD2, mul_zero, add_zero] at hconv
  have hR_bound : R_J T (1 / 4) (by norm_num) ≤
      2 * (t : ℝ) * (η t : ℝ) / (1 + 2 * (η t : ℝ)) := by
    have hlam_cast : (lam : ℝ) = (2 * (η t : ℝ)) / (1 + 2 * (η t : ℝ)) := by
      dsimp [lam]; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_left hR0 (Rat.cast_nonneg.mpr hlam0)
    have hcomb := le_trans hconv hmul
    rw [hlam_cast] at hcomb
    calc
      R_J T (1 / 4) (by norm_num) ≤ 2 * (η t : ℝ) / (1 + 2 * (η t : ℝ)) * (t : ℝ) := hcomb
      _ = 2 * (t : ℝ) * (η t : ℝ) / (1 + 2 * (η t : ℝ)) := by ring
  refine ⟨hR_bound, ?_⟩
  have hdenR_ge1 : (1 : ℝ) ≤ 1 + 2 * (η t : ℝ) := by
    have : (0 : ℝ) ≤ (η t : ℝ) := Rat.cast_nonneg.mpr hη_pos.le
    linarith
  have hnum_nn : 0 ≤ 2 * (t : ℝ) * (η t : ℝ) := by
    have : (0 : ℝ) ≤ (η t : ℝ) := Rat.cast_nonneg.mpr hη_pos.le
    positivity
  have hdiv_le : 2 * (t : ℝ) * (η t : ℝ) / (1 + 2 * (η t : ℝ)) ≤ 2 * (t : ℝ) * (η t : ℝ) :=
    div_le_self hnum_nn hdenR_ge1
  have hB_le : 2 * (t : ℝ) * (η t : ℝ) ≤ 2 * (B : ℝ) := by
    have h1 : (t : ℝ) * (η t : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_band
    linarith
  exact le_trans hR_bound (le_trans hdiv_le hB_le)

/-- Pairwise cyclic distance in `sparseCyclicTable` over `Fin (2 ^ (h + J))`. -/
def sparseCycDist (h J : ℕ) (W₀ : Fin (2 ^ h) → ℤ)
    (x y : Fin (2 ^ (h + J))) : ℚ :=
  let M : ℕ := 2 ^ h
  let hM : 0 < M := pow_pos (by decide) h
  let proj : Fin (2 ^ (h + J)) → Fin M := fun z => ⟨z.1 % M, Nat.mod_lt _ hM⟩
  if x = y then 0
  else 1 / 2 + (W₀ (cycSub hM (proj x) (proj y)) : ℚ) / (2 * (J : ℚ))

/-- Canonical distinct-pair decoder for `sparseCyclicTable` queries. -/
def sparsePairOfQ (h J : ℕ) (h1 : 1 ≤ h + J)
    (q : Fin (2 ^ (h + J) * 2 ^ (h + J))) :
    Fin (2 ^ (h + J)) × Fin (2 ^ (h + J)) :=
  let N : ℕ := 2 ^ (h + J)
  let hN : 0 < N := pow_pos (by decide) (h + J)
  let p := finProdFinEquiv.symm q
  if p.1 = p.2 then (p.1, cycAdd hN ⟨1, by
    have h2 : 2 ≤ N := by
      dsimp [N]
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (h + J) := Nat.pow_le_pow_right (by decide) h1
    exact lt_of_lt_of_le (by decide) h2⟩ p.1)
  else p

lemma sparsePairOfQ_ne (h J : ℕ) (h1 : 1 ≤ h + J)
    (q : Fin (2 ^ (h + J) * 2 ^ (h + J))) :
    (sparsePairOfQ h J h1 q).1 ≠ (sparsePairOfQ h J h1 q).2 := by
  let N : ℕ := 2 ^ (h + J)
  dsimp [sparsePairOfQ]
  split_ifs with hpp
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp [cycAdd] at hv
    have h2 : 2 ≤ N := by
      dsimp [N]
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (h + J) := Nat.pow_le_pow_right (by decide) h1
    have hmod :
        (1 + (finProdFinEquiv.symm q).1.1) % N ≠ (finProdFinEquiv.symm q).1.1 := by
      intro hm
      have hlt := (finProdFinEquiv.symm q).1.2
      by_cases hc : 1 + (finProdFinEquiv.symm q).1.1 < N
      · rw [Nat.mod_eq_of_lt hc] at hm; omega
      · have hm' : (1 + (finProdFinEquiv.symm q).1.1) % N = 0 := by
          have : 1 + (finProdFinEquiv.symm q).1.1 = N := by omega
          rw [this, Nat.mod_self]
        rw [hm'] at hm; omega
    exact hmod hv.symm
  · exact hpp

lemma sparsePairOfQ_of_ne (h J : ℕ) (h1 : 1 ≤ h + J)
    {u v : Fin (2 ^ (h + J))} (huv : u ≠ v) :
    sparsePairOfQ h J h1 (finProdFinEquiv (u, v)) = (u, v) := by
  dsimp [sparsePairOfQ]
  rw [Equiv.symm_apply_apply]
  simp [huv]

/-- Explicit §12.5 cyclic embedding table over `Fin (2 ^ (h + J))` with raw price `2 * (J + W)`. -/
def sparseCyclicTable (h J : ℕ) (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (W₀ : Fin (2 ^ h) → ℤ) (B_int : ℕ) (hJ5B : 5 * B_int ≤ J)
    (hW_bound : ∀ d : Fin (2 ^ h), |W₀ d| ≤ (B_int : ℤ)) : LossTable :=
  let M : ℕ := 2 ^ h
  let hM : 0 < M := pow_pos (by decide) h
  let N : ℕ := 2 ^ (h + J)
  let hN : 0 < N := pow_pos (by decide) (h + J)
  let proj : Fin N → Fin M := fun z => ⟨z.1 % M, Nat.mod_lt _ hM⟩
  { X := N
    Q := N * N
    A := 2
    hX := hN
    hQ := mul_pos hN hN
    hA := by decide
    c := fun x q a =>
      let uv := sparsePairOfQ h J (by omega) q
      if a.1 = 0 then (if x = uv.1 then sparseCycDist h J W₀ uv.1 uv.2 else 0)
      else (if x = uv.2 then sparseCycDist h J W₀ uv.1 uv.2 else 0)
    h_bounds := fun x q a => by
      have hJ_pos : (0 : ℚ) < (J : ℚ) := Nat.cast_pos.mpr (by omega)
      have hdist_b : ∀ u v, 0 ≤ sparseCycDist h J W₀ u v ∧ sparseCycDist h J W₀ u v ≤ 1 := by
        intro u v
        dsimp [sparseCycDist]
        by_cases huv : u = v
        · simp [huv]
        · simp only [huv, ↓reduceIte]
          have hWb := hW_bound (cycSub hM (proj u) (proj v))
          have hWq1 : -(B_int : ℚ) ≤ (W₀ (cycSub hM (proj u) (proj v)) : ℚ) := by
            exact_mod_cast (abs_le.mp hWb).1
          have hWq2 : (W₀ (cycSub hM (proj u) (proj v)) : ℚ) ≤ (B_int : ℚ) := by
            exact_mod_cast (abs_le.mp hWb).2
          have hBJ : (B_int : ℚ) / (2 * (J : ℚ)) ≤ 1 / 10 := by
            rw [div_le_div_iff₀ (mul_pos two_pos hJ_pos) (by positivity)]
            have h1 : (B_int : ℚ) * 10 ≤ 2 * (J : ℚ) := by
              exact_mod_cast (by omega : B_int * 10 ≤ 2 * J)
            linarith
          have hdiv1 : -(1 / 10 : ℚ) ≤
              (W₀ (cycSub hM (proj u) (proj v)) : ℚ) / (2 * (J : ℚ)) := by
            have hneg := div_le_div_of_nonneg_right hWq1 (by positivity : (0 : ℚ) ≤ 2 * (J : ℚ))
            rw [neg_div] at hneg
            linarith
          have hdiv2 : (W₀ (cycSub hM (proj u) (proj v)) : ℚ) / (2 * (J : ℚ)) ≤ 1 / 10 := by
            have := div_le_div_of_nonneg_right hWq2 (by positivity : (0 : ℚ) ≤ 2 * (J : ℚ))
            linarith
          exact ⟨by linarith, by linarith⟩
      dsimp
      by_cases ha : a.1 = 0 <;> simp only [ha, ↓reduceIte]
      · by_cases hx : x = (sparsePairOfQ h J (by omega) q).1 <;> simp [hx, hdist_b]
      · by_cases hx : x = (sparsePairOfQ h J (by omega) q).2 <;> simp [hx, hdist_b]
    h_row_min := fun x q => by
      have hne_pair := sparsePairOfQ_ne h J (by omega) q
      by_cases hx : x = (sparsePairOfQ h J (by omega) q).1
      · refine ⟨⟨1, by decide⟩, ?_⟩
        have hx2 : x ≠ (sparsePairOfQ h J (by omega) q).2 := by rwa [hx]
        simp [hx2]
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp [hx] }

lemma sparseCyclicTable_isMetric12 (h J : ℕ) (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (W₀ : Fin (2 ^ h) → ℤ) (B_int : ℕ) (hB : 1 ≤ B_int) (hJ5B : 5 * B_int ≤ J)
    (hW_symm : ∀ d : Fin (2 ^ h), W₀ (cycNeg (pow_pos (by decide) h) d) = W₀ d)
    (hW_bound : ∀ d : Fin (2 ^ h), |W₀ d| ≤ (B_int : ℤ))
    (η : ℚ) (hη0 : 0 < η) (hη18 : η ≤ 1 / 8)
    (hband : (B_int : ℚ) < 2 * (J : ℚ) * η) :
    IsSparseCyclicMetric12 (h + J) η (sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound) := by
  let _ := hB
  let T := sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound
  let M : ℕ := 2 ^ h
  let hM : 0 < M := pow_pos (by decide) h
  let N : ℕ := 2 ^ (h + J)
  let hN : 0 < N := pow_pos (by decide) (h + J)
  let proj : Fin N → Fin M := fun z => ⟨z.1 % M, Nat.mod_lt _ hM⟩
  have hJ_pos : (0 : ℚ) < (J : ℚ) := Nat.cast_pos.mpr (by omega)
  have hband_div : (B_int : ℚ) / (2 * (J : ℚ)) < η := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hdist_band : ∀ x y : Fin N, x ≠ y →
      1 / 2 - η < sparseCycDist h J W₀ x y ∧ sparseCycDist h J W₀ x y < 1 / 2 + η := by
    intro x y hxy
    dsimp [sparseCycDist]
    simp only [hxy, ↓reduceIte]
    have hWb := hW_bound (cycSub hM (proj x) (proj y))
    have hWq1 : -(B_int : ℚ) ≤ (W₀ (cycSub hM (proj x) (proj y)) : ℚ) := by
      exact_mod_cast (abs_le.mp hWb).1
    have hWq2 : (W₀ (cycSub hM (proj x) (proj y)) : ℚ) ≤ (B_int : ℚ) := by
      exact_mod_cast (abs_le.mp hWb).2
    have hdiv1 : -((B_int : ℚ) / (2 * (J : ℚ))) ≤
        (W₀ (cycSub hM (proj x) (proj y)) : ℚ) / (2 * (J : ℚ)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hWq1 (by positivity)
    have hdiv2 : (W₀ (cycSub hM (proj x) (proj y)) : ℚ) / (2 * (J : ℚ)) ≤
        (B_int : ℚ) / (2 * (J : ℚ)) :=
      div_le_div_of_nonneg_right hWq2 (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hdist_two_fifths : ∀ x y : Fin N, x ≠ y →
      2 / 5 ≤ sparseCycDist h J W₀ x y ∧ sparseCycDist h J W₀ x y ≤ 3 / 5 := by
    intro x y hxy
    dsimp [sparseCycDist]
    simp only [hxy, ↓reduceIte]
    have hWb := hW_bound (cycSub hM (proj x) (proj y))
    have hWq1 : -(B_int : ℚ) ≤ (W₀ (cycSub hM (proj x) (proj y)) : ℚ) := by
      exact_mod_cast (abs_le.mp hWb).1
    have hWq2 : (W₀ (cycSub hM (proj x) (proj y)) : ℚ) ≤ (B_int : ℚ) := by
      exact_mod_cast (abs_le.mp hWb).2
    have hBJ : (B_int : ℚ) / (2 * (J : ℚ)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (B_int : ℚ) * 10 ≤ 2 * (J : ℚ) := by exact_mod_cast (by omega : B_int * 10 ≤ 2 * J)
      linarith
    have hdiv1 : -(1 / 10 : ℚ) ≤ (W₀ (cycSub hM (proj x) (proj y)) : ℚ) / (2 * (J : ℚ)) := by
      have hneg := div_le_div_of_nonneg_right hWq1 (by positivity : (0 : ℚ) ≤ 2 * (J : ℚ))
      rw [neg_div] at hneg
      linarith
    have hdiv2 : (W₀ (cycSub hM (proj x) (proj y)) : ℚ) / (2 * (J : ℚ)) ≤ 1 / 10 := by
      have := div_le_div_of_nonneg_right hWq2 (by positivity : (0 : ℚ) ≤ 2 * (J : ℚ))
      linarith
    exact ⟨by linarith, by linarith⟩
  have hdiag : ∀ x : Fin N, sparseCycDist h J W₀ x x = 0 := fun x => by
    simp [sparseCycDist]
  have hsymm_d : ∀ x y : Fin N, sparseCycDist h J W₀ x y = sparseCycDist h J W₀ y x := by
    intro x y
    dsimp [sparseCycDist]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := fun h => hxy h.symm
      simp only [hxy, hyx, ↓reduceIte]
      have hsym := hW_symm (cycSub hM (proj x) (proj y))
      rw [cycNeg_cycSub] at hsym
      rw [hsym]
  have htri_d : ∀ x y z : Fin N,
      sparseCycDist h J W₀ x z ≤ sparseCycDist h J W₀ x y + sparseCycDist h J W₀ y z := by
    intro x y z
    by_cases hxz : x = z
    · subst hxz
      simp only [sparseCycDist, ↓reduceIte]
      have hnn : ∀ u v : Fin N, 0 ≤ sparseCycDist h J W₀ u v := fun u v => by
        by_cases huv : u = v
        · simp [sparseCycDist, huv]
        · linarith [(hdist_two_fifths u v huv).1]
      exact add_nonneg (hnn x y) (hnn y x)
    · by_cases hxy : x = y
      · subst hxy; simp [sparseCycDist]
      · by_cases hyz : y = z
        · subst hyz; simp [sparseCycDist]
        · linarith [(hdist_two_fifths x z hxz).2, (hdist_two_fifths x y hxy).1,
            (hdist_two_fifths y z hyz).1]
  have hshift_d : ∀ c x y : Fin N,
      sparseCycDist h J W₀ (cycAdd hN c x) (cycAdd hN c y) = sparseCycDist h J W₀ x y := by
    intro c x y
    dsimp [sparseCycDist]
    have hadd_inj : cycAdd hN c x = cycAdd hN c y ↔ x = y := by
      constructor
      · intro heq
        have hs := cycSub_cycAdd hN c x y
        rw [heq, cycSub_self] at hs
        have hzero : cycSub hN x y = ⟨0, hN⟩ → x = y := by
          intro h0
          have hv := congrArg Fin.val h0
          dsimp [cycSub] at hv
          change (x.1 + N - y.1) % N = 0 at hv
          have hxN : x.1 < N := x.2
          have hyN : y.1 < N := y.2
          ext
          by_cases hxy : y.1 ≤ x.1
          · have heq1 : x.1 + N - y.1 = N + (x.1 - y.1) := by omega
            have hlt : x.1 - y.1 < N := by omega
            rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at hv
            omega
          · have hlt : x.1 + N - y.1 < N := by omega
            rw [Nat.mod_eq_of_lt hlt] at hv
            omega
        exact hzero hs.symm
      · intro heq; rw [heq]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
    · have hne : cycAdd hN c x ≠ cycAdd hN c y := fun h => hxy (hadd_inj.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
        ite_eq_right_iff.mpr (fun h => absurd h hxy), cycSub_proj_cycAdd]
  refine ⟨by omega, hη0, hη18, rfl, rfl, sparseCycDist h J W₀,
    hdiag, hsymm_d, htri_d, hshift_d, hdist_band, ?_⟩
  intro q
  have hne_pair := sparsePairOfQ_ne h J (by omega) q
  refine ⟨(sparsePairOfQ h J (by omega) q).1, (sparsePairOfQ h J (by omega) q).2,
    hne_pair, fun a0 a1 ha0 ha1 => ⟨fun x => ?_, fun x => ?_⟩⟩
  · dsimp only [T, sparseCyclicTable]; simp only [ha0, ↓reduceIte]; rfl
  · dsimp only [T, sparseCyclicTable]
    have ha1_ne : a1.1 ≠ 0 := by omega
    simp only [ha1_ne, ↓reduceIte]; rfl

/-- Endpoint inequality `(12.3)` for `sparseCyclicTable` (`0 ≤ t ≤ 1/2`, `J ≥ 5B`). -/
lemma sparse_cyclic_endpoint_ineq_12_3 (J B : ℝ) (t W EW : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hB : 0 ≤ B) (hJ : 5 * B ≤ J)
    (hW : -B ≤ W ∧ W ≤ B) (hEW : 2 * t ^ 2 * W - (1 - 4 * t ^ 2) * B ≤ EW) :
    0 ≤ (1 - 2 * t) * (J - 5 * B) ∧
      (1 - 2 * t) * (J - 5 * B) ≤ J + 2 * EW - 2 * t * (J + W) := by
  have h12t : 0 ≤ 1 - 2 * t := by linarith
  have hJ5B : 0 ≤ J - 5 * B := by linarith
  refine ⟨mul_nonneg h12t hJ5B, ?_⟩
  have h1 : J + 2 * EW - 2 * t * (J + W) ≥
      J + 2 * (2 * t ^ 2 * W - (1 - 4 * t ^ 2) * B) - 2 * t * (J + W) := by linarith
  have hfac : J + 2 * (2 * t ^ 2 * W - (1 - 4 * t ^ 2) * B) - 2 * t * (J + W) =
      (1 - 2 * t) * (J - 2 * t * W - 2 * (1 + 2 * t) * B) := by ring
  have hW_mul : 2 * t * W ≤ 2 * t * B := mul_le_mul_of_nonneg_left hW.2 (by linarith)
  have hB_le : 2 * t * B + 2 * (1 + 2 * t) * B ≤ 5 * B := by
    have h6t : (2 + 6 * t) ≤ 5 := by linarith
    nlinarith [hB, h6t]
  have hinner : J - 5 * B ≤ J - 2 * t * W - 2 * (1 + 2 * t) * B := by linarith
  have hmul := mul_le_mul_of_nonneg_left hinner h12t
  linarith

/-- Total pairwise score sum `Ψ(F)` on a nonempty word family `F ⊆ (Fin (2^h))^b`. -/
noncomputable def cycPsi {h b : ℕ} (hM : 0 < 2 ^ h) (W₀ : Fin (2 ^ h) → ℤ)
    (F : Finset (Word (2 ^ h) b)) : ℝ :=
  if hF : F.Nonempty then
    (F ×ˢ F).sup'
      ⟨(hF.choose, hF.choose), Finset.mem_product.mpr ⟨hF.choose_spec, hF.choose_spec⟩⟩
      (fun p => ∑ i : Fin b, (W₀ (cycSub hM (p.1 i) (p.2 i)) : ℝ))
  else 0

lemma le_cycPsi {h b : ℕ} (hM : 0 < 2 ^ h) (W₀ : Fin (2 ^ h) → ℤ)
    {F : Finset (Word (2 ^ h) b)} (hF : F.Nonempty)
    {u v : Word (2 ^ h) b} (hu : u ∈ F) (hv : v ∈ F) :
    ∑ i : Fin b, (W₀ (cycSub hM (u i) (v i)) : ℝ) ≤ cycPsi hM W₀ F := by
  rw [cycPsi, dite_eq_left_of_eq_true (eq_true hF)]
  let H : (F ×ˢ F).Nonempty :=
    ⟨(hF.choose, hF.choose), Finset.mem_product.mpr ⟨hF.choose_spec, hF.choose_spec⟩⟩
  let f : Word (2 ^ h) b × Word (2 ^ h) b → ℝ :=
    fun p => ∑ i : Fin b, (W₀ (cycSub hM (p.1 i) (p.2 i)) : ℝ)
  exact (@Finset.sup'_le_iff ℝ (Word (2 ^ h) b × Word (2 ^ h) b) _
    (F ×ˢ F) H f ((F ×ˢ F).sup' H f)).1 le_rfl (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)

lemma cycPsi_le_of_forall {h b : ℕ} (hM : 0 < 2 ^ h) (W₀ : Fin (2 ^ h) → ℤ)
    {F : Finset (Word (2 ^ h) b)} (hF : F.Nonempty) {C : ℝ}
    (hbound : ∀ u ∈ F, ∀ v ∈ F, ∑ i : Fin b, (W₀ (cycSub hM (u i) (v i)) : ℝ) ≤ C) :
    cycPsi hM W₀ F ≤ C := by
  rw [cycPsi, dite_eq_left_of_eq_true (eq_true hF)]
  exact Finset.sup'_le _ _ (fun p hp =>
    hbound p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)

/-- Pressure `P_W` of cyclic score `W₀` on `Fin (2^h)`. -/
noncomputable def cycPW (h : ℕ) (W₀ : Fin (2 ^ h) → ℤ) : ℝ :=
  sSup { r : ℝ | ∃ (b : ℕ+) (F : Finset (Word (2 ^ h) b.1)),
    F.Nonempty ∧ r = (log2 (F.card : ℝ) - cycPsi (pow_pos (by decide) h) W₀ F) / (b.1 : ℝ) }

/-- Zero-score capacity `A_W` of cyclic score `W₀` on `Fin (2^h)`. -/
noncomputable def cycAW (h : ℕ) (W₀ : Fin (2 ^ h) → ℤ) : ℝ :=
  sSup { r : ℝ | ∃ (b : ℕ+) (F : Finset (Word (2 ^ h) b.1)),
    F.Nonempty ∧ cycPsi (pow_pos (by decide) h) W₀ F ≤ 0 ∧
      r = log2 (F.card : ℝ) / (b.1 : ℝ) }

lemma cycAdd_eq_iff_cycSub {M : ℕ} (hM : 0 < M) (c u v : Fin M) :
    cycAdd hM c u = v ↔ c = cycSub hM v u := by
  constructor
  · intro heq
    have hcomm : cycAdd hM c u = cycAdd hM u c := by
      ext; dsimp [cycAdd]; congr 1; omega
    have hsub := cycSub_cycAdd hM u c ⟨0, hM⟩
    have h0 : cycAdd hM u ⟨0, hM⟩ = u := by
      ext; dsimp [cycAdd]; simp [Nat.mod_eq_of_lt u.2]
    have h1 : cycSub hM c ⟨0, hM⟩ = c := by
      ext; dsimp [cycSub]; simp [Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
    rw [← hcomm, heq, h0, h1] at hsub
    exact hsub.symm
  · intro heq
    subst heq
    ext
    dsimp [cycAdd, cycSub]
    by_cases huv : u.1 ≤ v.1
    · have h1 : v.1 + M - u.1 = M + (v.1 - u.1) := by omega
      have hlt : v.1 - u.1 < M := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      have h2 : v.1 - u.1 + u.1 = v.1 := by omega
      rw [h2, Nat.mod_eq_of_lt v.2]
    · have hlt : v.1 + M - u.1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : v.1 + M - u.1 + u.1 = M + v.1 := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt v.2]

lemma cycSub_inj_right {M : ℕ} (hM : 0 < M) (a u₁ u₂ : Fin M)
    (heq : cycSub hM a u₁ = cycSub hM a u₂) : u₁ = u₂ := by
  have hv := congrArg Fin.val heq
  dsimp [cycSub] at hv
  ext
  by_cases h1 : u₁.1 ≤ a.1 <;> by_cases h2 : u₂.1 ≤ a.1
  · have ha1 : a.1 + M - u₁.1 = M + (a.1 - u₁.1) := by omega
    have ha2 : a.1 + M - u₂.1 = M + (a.1 - u₂.1) := by omega
    rw [ha1, ha2, Nat.add_mod_left, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have ha1 : a.1 + M - u₁.1 = M + (a.1 - u₁.1) := by omega
    rw [ha1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have ha2 : a.1 + M - u₂.1 = M + (a.1 - u₂.1) := by omega
    rw [ha2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

lemma cycPsi_nonneg_of_zero {h b : ℕ} (hM : 0 < 2 ^ h) (W₀ : Fin (2 ^ h) → ℤ)
    (hW_zero : W₀ 0 = 0) {F : Finset (Word (2 ^ h) b)} (hF : F.Nonempty) :
    0 ≤ cycPsi hM W₀ F := by
  let u0 := hF.choose
  have hu0 : u0 ∈ F := hF.choose_spec
  have h0 : ∑ i : Fin b, (W₀ (cycSub hM (u0 i) (u0 i)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [cycSub_self, show (⟨0, hM⟩ : Fin (2 ^ h)) = 0 from rfl, hW_zero, Int.cast_zero]
  have hle := le_cycPsi hM W₀ hF hu0 hu0
  linarith

lemma cycAW_nonempty {h : ℕ} (W₀ : Fin (2 ^ h) → ℤ) (hW_zero : W₀ 0 = 0) :
    { r : ℝ | ∃ (b : ℕ+) (F : Finset (Word (2 ^ h) b.1)),
      F.Nonempty ∧ cycPsi (pow_pos (by decide) h) W₀ F ≤ 0 ∧
        r = log2 (F.card : ℝ) / (b.1 : ℝ) }.Nonempty := by
  let u0 : Word (2 ^ h) 1 := fun _ => ⟨0, pow_pos (by decide) h⟩
  let F0 : Finset (Word (2 ^ h) 1) := {u0}
  have hF0 : F0.Nonempty := ⟨u0, Finset.mem_singleton_self u0⟩
  refine ⟨0, 1, F0, hF0, ?_, ?_⟩
  · refine cycPsi_le_of_forall (pow_pos (by decide) h) W₀ hF0 (fun u hu v hv => ?_)
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    refine Finset.sum_nonpos (fun i _ => ?_)
    rw [cycSub_self, show (⟨0, pow_pos (by decide) h⟩ : Fin (2 ^ h)) = 0 from rfl,
      hW_zero, Int.cast_zero]
  · simp only [F0, Finset.card_singleton, Nat.cast_one, log2_one, zero_div]

lemma cycPW_bddAbove {h : ℕ} (W₀ : Fin (2 ^ h) → ℤ) (hW_zero : W₀ 0 = 0) :
    BddAbove { r : ℝ | ∃ (b : ℕ+) (F : Finset (Word (2 ^ h) b.1)),
      F.Nonempty ∧ r = (log2 (F.card : ℝ) - cycPsi (pow_pos (by decide) h) W₀ F) /
        (b.1 : ℝ) } := by
  refine ⟨(h : ℝ), ?_⟩
  rintro r ⟨b, F, hF, rfl⟩
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hcard_le : (F.card : ℝ) ≤ (2 : ℝ) ^ (h * b.1) := by
    have h1 : F.card ≤ Fintype.card (Word (2 ^ h) b.1) := Finset.card_le_univ _
    have h2 : Fintype.card (Word (2 ^ h) b.1) = (2 ^ h) ^ b.1 := by
      simp only [Fintype.card_fun, Fintype.card_fin]
    have h3 : (2 ^ h) ^ b.1 = 2 ^ (h * b.1) := (pow_mul 2 h b.1).symm
    rw [h2, h3] at h1
    exact_mod_cast h1
  have hlog := log2_le_log2 hcard_pos hcard_le
  rw [log2_pow_eq (by norm_num) (h * b.1), log2_two, mul_one, Nat.cast_mul] at hlog
  have hpsi := cycPsi_nonneg_of_zero (pow_pos (by decide) h) W₀ hW_zero hF
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  rw [div_le_iff₀ hb_pos]
  linarith

lemma shannonEntropy_uniform_finset {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) :
    let μ : α → ℝ := fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0
    IsProbDist μ ∧ shannonEntropy μ = log2 (S.card : ℝ) := by
  intro μ
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hμ : IsProbDist μ := by
    refine ⟨fun x => by dsimp [μ]; split_ifs <;> positivity, ?_⟩
    dsimp [μ]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun x : α => x ∈ S) = S := by ext x; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos.ne']
  refine ⟨hμ, ?_⟩
  unfold shannonEntropy
  have hterm : ∀ x : α, (if μ x = 0 then (0 : ℝ) else μ x * log2 (μ x)) =
      if x ∈ S then (S.card : ℝ)⁻¹ * (-log2 (S.card : ℝ)) else 0 := by
    intro x
    by_cases hx : x ∈ S
    · have hne : μ x ≠ 0 := by dsimp [μ]; simp [hx, hS_pos.ne']
      simp only [hne, ↓reduceIte, hx]
      dsimp [μ]
      simp only [hx, ↓reduceIte]
      unfold log2
      rw [Real.log_inv]
      ring
    · have heq0 : μ x = 0 := by dsimp [μ]; simp [hx]
      simp [heq0, hx]
  simp_rw [hterm, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun x : α => x ∈ S) = S := by ext x; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul, neg_neg]

lemma shannonEntropy_word_le_sum {X b : ℕ} {μ : Word X b → ℝ} (hμ : IsProbDist μ) :
    shannonEntropy μ ≤
      ∑ i : Fin b, shannonEntropy (fun x : Fin X => ∑ w : Word X b, if w i = x then μ w else 0) :=
  by
  let marg : Fin b → Fin X → ℝ := fun i x => ∑ w : Word X b, if w i = x then μ w else 0
  have hmarg : ∀ i, IsProbDist (marg i) := fun i => marginal_isProbDist hμ i
  let q : Word X b → ℝ := fun w => ∏ i : Fin b, marg i (w i)
  have hq : IsProbDist q := by
    refine ⟨fun w => Finset.prod_nonneg (fun i _ => (hmarg i).1 _), ?_⟩
    dsimp [q]
    rw [← Fintype.prod_sum (fun i x => marg i x)]
    calc
      ∏ i : Fin b, ∑ x : Fin X, marg i x = ∏ _i : Fin b, (1 : ℝ) :=
          Finset.prod_congr rfl (fun i _ => (hmarg i).2)
      _ = 1 := by simp
  have hac : ∀ w : Word X b, μ w ≠ 0 → 0 < q w := by
    intro w hw
    dsimp [q]
    refine Finset.prod_pos (fun i _ => ?_)
    have hle : μ w ≤ marg i (w i) := by
      have h1 := Finset.single_le_sum (f := fun u : Word X b => if u i = w i then μ u else 0)
        (fun u _ => by by_cases h : u i = w i <;> simp [h, hμ.1 u]) (Finset.mem_univ w)
      simpa using h1
    exact lt_of_lt_of_le (lt_of_le_of_ne (hμ.1 w) (Ne.symm hw)) hle
  have hkl : 0 ≤ klDiv μ q := klDiv_nonneg hμ hq hac
  have hkl_eq : klDiv μ q = (∑ i : Fin b, shannonEntropy (marg i)) - shannonEntropy μ := by
    unfold klDiv shannonEntropy
    have hterm : ∀ w : Word X b,
        (if μ w = 0 then (0 : ℝ) else μ w * log2 (μ w / q w)) =
          (if μ w = 0 then 0 else μ w * log2 (μ w)) -
            ∑ i : Fin b, μ w * (if marg i (w i) = 0 then 0 else log2 (marg i (w i))) := by
      intro w
      by_cases hw : μ w = 0
      · simp [hw]
      · have hqw := hac w hw
        have hw_pos : 0 < μ w := lt_of_le_of_ne (hμ.1 w) (Ne.symm hw)
        have hmi_pos : ∀ i : Fin b, 0 < marg i (w i) := by
          intro i
          have hle : μ w ≤ marg i (w i) := by
            have h1 := Finset.single_le_sum
              (f := fun u : Word X b => if u i = w i then μ u else 0)
              (fun u _ => by by_cases h : u i = w i <;> simp [h, hμ.1 u]) (Finset.mem_univ w)
            simpa using h1
          exact lt_of_lt_of_le hw_pos hle
        simp only [hw, ↓reduceIte]
        rw [log2_div_sub hw_pos hqw]
        have hlogq : log2 (q w) = ∑ i : Fin b,
            if marg i (w i) = 0 then 0 else log2 (marg i (w i)) := by
          dsimp [q]
          have hlog_prod : Real.log (∏ i : Fin b, marg i (w i)) =
              ∑ i : Fin b, Real.log (marg i (w i)) :=
            Real.log_prod (fun i _ => (hmi_pos i).ne')
          unfold log2
          rw [hlog_prod, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [(hmi_pos i).ne', div_eq_mul_inv]
        rw [hlogq, mul_sub, Finset.mul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum_marg :
        ∑ w : Word X b, ∑ i : Fin b, μ w * (if marg i (w i) = 0 then 0 else log2 (marg i (w i))) =
        ∑ i : Fin b, ∑ x : Fin X,
          if marg i x = 0 then 0 else marg i x * log2 (marg i x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h1 : ∀ x : Fin X,
          (if marg i x = 0 then (0 : ℝ) else marg i x * log2 (marg i x)) =
            ∑ w : Word X b, if w i = x then
              μ w * (if marg i (w i) = 0 then 0 else log2 (marg i (w i))) else 0 := by
        intro x
        by_cases hmx : marg i x = 0
        · simp only [hmx, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero (fun w _ => ?_)
          by_cases hw : w i = x
          · subst hw; simp [hmx]
          · simp [hw]
        · simp only [hmx, ↓reduceIte]
          have hsum_w : ∑ w : Word X b, (if w i = x then μ w * log2 (marg i x) else 0) =
              (∑ w : Word X b, if w i = x then μ w else 0) * log2 (marg i x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun w _ => by by_cases hw : w i = x <;> simp [hw])
          rw [← hsum_w]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          by_cases hw : w i = x
          · subst hw; simp [hmx]
          · simp [hw]
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun w _ => by simp)
    rw [hsum_marg, Finset.sum_neg_distrib]
    ring
  linarith

private lemma sparse_cyclic_upper_coord_bound (h J : ℕ) (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (W₀ : Fin (2 ^ h) → ℤ) (B_int : ℕ) (hJ5B : 5 * B_int ≤ J)
    (hW_zero : W₀ 0 = 0)
    (hW_symm : ∀ d : Fin (2 ^ h), W₀ (cycNeg (pow_pos (by decide) h) d) = W₀ d)
    (hW_bound : ∀ d : Fin (2 ^ h), |W₀ d| ≤ (B_int : ℤ))
    (b' : ℕ+) (μ : Word (2 ^ (h + J)) b'.1 → ℝ) (hμ : IsProbDist μ) (i : Fin b'.1) :
    let T_cyc := sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound
    let hM : 0 < 2 ^ h := pow_pos (by decide) h
    let proj : Fin (2 ^ (h + J)) → Fin (2 ^ h) := fun z => ⟨z.1 % 2 ^ h, Nat.mod_lt _ hM⟩
    g T_cyc (fun x => ∑ z : Word (2 ^ (h + J)) b'.1,
      @ite ℝ (z i = x) (Classical.propDecidable _) (μ z) 0) ≤
      1 / 4 + (∑ z : Word (2 ^ (h + J)) b'.1, ∑ z' : Word (2 ^ (h + J)) b'.1,
        μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)) / (2 * (J : ℝ)) := by
          classical
          intro T_cyc hM proj
          let M : ℕ := 2 ^ h
          let N : ℕ := 2 ^ (h + J)
          let μ_i : Fin N → ℝ := fun x => ∑ z : Word N b'.1, if z i = x then μ z else 0
          have hμ_i : IsProbDist μ_i := marginal_isProbDist hμ i
          have hg_eq :
              g T_cyc (fun x => ∑ z : Word N b'.1,
                @ite ℝ (z i = x) (Classical.propDecidable _) (μ z) 0) = g T_cyc μ_i :=
            congrArg (g T_cyc) (funext (fun x => Finset.sum_congr rfl (fun z _ => by
              split_ifs <;> rfl)))
          rw [hg_eq]
          have hEW_marg :
              ∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) =
              ∑ x : Fin N, ∑ y : Fin N,
                μ_i x * μ_i y * (W₀ (cycSub hM (proj x) (proj y)) : ℝ) := by
            dsimp [μ_i]
            have hterm : ∀ x y : Fin N,
                (∑ z : Word N b'.1, if z i = x then μ z else 0) *
                  (∑ z' : Word N b'.1, if z' i = y then μ z' else 0) *
                    (W₀ (cycSub hM (proj x) (proj y)) : ℝ) =
                ∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                  if z i = x ∧ z' i = y then
                    μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)
                  else 0 := by
              intro x y
              rw [Finset.sum_mul, Finset.sum_mul]
              have hinner : ∀ z : Word N b'.1,
                  (if z i = x then μ z else 0) *
                    (∑ z' : Word N b'.1, if z' i = y then μ z' else 0) *
                      (W₀ (cycSub hM (proj x) (proj y)) : ℝ) =
                  ∑ z' : Word N b'.1,
                    if z i = x ∧ z' i = y then
                      μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)
                    else 0 := by
                intro z
                rw [mul_assoc]
                simp_rw [Finset.sum_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun z' _ => ?_)
                by_cases hx : z i = x <;> by_cases hy : z' i = y
                · subst hx; subst hy; simp [mul_assoc]
                · simp [hx, hy]
                · simp [hx, hy]
                · simp [hx, hy]
              exact Finset.sum_congr rfl (fun z _ => hinner z)
            have hswap_xy : ∀ z : Word N b'.1,
                ∑ x : Fin N, ∑ y : Fin N, ∑ z' : Word N b'.1,
                  (if z i = x ∧ z' i = y then
                    μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) else 0) =
                ∑ z' : Word N b'.1,
                  μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) := by
              intro z
              have h1 : ∀ z' : Word N b'.1,
                  ∑ x : Fin N, ∑ y : Fin N,
                    (if z i = x ∧ z' i = y then
                      μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) else 0) =
                  μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) := by
                intro z'
                rw [Finset.sum_eq_single (z i)]
                · rw [Finset.sum_eq_single (z' i)]
                  · simp
                  · intro y _ hy; simp [hy.symm]
                  · intro hm; exact False.elim (hm (Finset.mem_univ _))
                · intro x _ hx
                  refine Finset.sum_eq_zero (fun y _ => ?_)
                  simp [hx.symm]
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
              rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
              exact Finset.sum_congr rfl (fun z' _ => h1 z')
            calc
              ∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                  μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)
                  = ∑ z : Word N b'.1, ∑ x : Fin N, ∑ y : Fin N, ∑ z' : Word N b'.1,
                      (if z i = x ∧ z' i = y then
                        μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)
                      else 0) :=
                    Finset.sum_congr rfl (fun z _ => (hswap_xy z).symm)
              _ = ∑ x : Fin N, ∑ y : Fin N, ∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                    (if z i = x ∧ z' i = y then
                      μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) else 0) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
              _ = ∑ x : Fin N, ∑ y : Fin N,
                    μ_i x * μ_i y * (W₀ (cycSub hM (proj x) (proj y)) : ℝ) := by
                    refine Finset.sum_congr rfl (fun x _ =>
                      Finset.sum_congr rfl (fun y _ => (hterm x y).symm))
          rw [hEW_marg]
          refine Finset.sup'_le (fin_univ_nonempty T_cyc.hQ) _ (fun q _ => ?_)
          let u0 := (sparsePairOfQ h J (by omega) q).1
          let v0 := (sparsePairOfQ h J (by omega) q).2
          have huv : u0 ≠ v0 := sparsePairOfQ_ne h J (by omega) q
          let t_mass : ℝ := min (μ_i u0) (μ_i v0)
          have ht0 : 0 ≤ t_mass := le_min (hμ_i.1 u0) (hμ_i.1 v0)
          have ht1 : t_mass ≤ 1 / 2 := by
            have hsum2 : μ_i u0 + μ_i v0 ≤ 1 := by
              have hsub : ({u0, v0} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hμ_i.1 x)
              rw [Finset.sum_pair huv, hμ_i.2] at hle
              exact hle
            linarith [min_le_left (μ_i u0) (μ_i v0), min_le_right (μ_i u0) (μ_i v0)]
          let W_uv : ℝ := (W₀ (cycSub hM (proj u0) (proj v0)) : ℝ)
          have hW_b : -(B_int : ℝ) ≤ W_uv ∧ W_uv ≤ (B_int : ℝ) := by
            have hb := abs_le.mp (hW_bound (cycSub hM (proj u0) (proj v0)))
            dsimp [W_uv]
            exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
          have hW_vu : (W₀ (cycSub hM (proj v0) (proj u0)) : ℝ) = W_uv := by
            have hsym := hW_symm (cycSub hM (proj u0) (proj v0))
            rw [cycNeg_cycSub] at hsym
            dsimp [W_uv]
            exact_mod_cast hsym
          let EW : ℝ := ∑ x : Fin N, ∑ y : Fin N,
            μ_i x * μ_i y * (W₀ (cycSub hM (proj x) (proj y)) : ℝ)
          have hEW_lb : 2 * t_mass ^ 2 * W_uv - (1 - 4 * t_mass ^ 2) * (B_int : ℝ) ≤ EW := by
            let f : Fin N × Fin N → ℝ := fun xy =>
              μ_i xy.1 * μ_i xy.2 * (W₀ (cycSub hM (proj xy.1) (proj xy.2)) : ℝ)
            let S4 : Finset (Fin N × Fin N) := {(u0, v0), (v0, u0), (u0, u0), (v0, v0)}
            have h12 : (u0, v0) ≠ (v0, u0) := fun h => huv (Prod.ext_iff.mp h).1
            have h13 : (u0, v0) ≠ (u0, u0) := fun h => huv (Prod.ext_iff.mp h).2.symm
            have h14 : (u0, v0) ≠ (v0, v0) := fun h => huv (Prod.ext_iff.mp h).1
            have h23 : (v0, u0) ≠ (u0, u0) := fun h => huv (Prod.ext_iff.mp h).1.symm
            have h24 : (v0, u0) ≠ (v0, v0) := fun h => huv (Prod.ext_iff.mp h).2
            have h34 : (u0, u0) ≠ (v0, v0) := fun h => huv (Prod.ext_iff.mp h).1
            have hEW_eq : EW = (∑ p ∈ S4, f p) + ∑ p ∈ Finset.univ \ S4, f p := by
              have hEW_prod : EW = ∑ p : Fin N × Fin N, f p := (Fintype.sum_prod_type f).symm
              rw [hEW_prod, add_comm (∑ p ∈ S4, f p)]
              exact (Finset.sum_sdiff (Finset.subset_univ S4)).symm
            have hS4_sum : ∑ p ∈ S4, f p = 2 * (μ_i u0 * μ_i v0) * W_uv := by
              dsimp [S4]
              rw [Finset.sum_insert (by simp [h12, h13, h14]),
                Finset.sum_insert (by simp [h23, h24]),
                Finset.sum_insert (by simp [h34]),
                Finset.sum_singleton]
              have h3 : f (u0, u0) = 0 := by simp [f, cycSub_self, hW_zero]
              have h4 : f (v0, v0) = 0 := by simp [f, cycSub_self, hW_zero]
              have h1 : f (u0, v0) = μ_i u0 * μ_i v0 * W_uv := rfl
              have h2 : f (v0, u0) = μ_i v0 * μ_i u0 * W_uv := by dsimp [f]; rw [hW_vu]
              rw [h1, h2, h3, h4]
              ring
            have hcomp_prob :
                ∑ p ∈ Finset.univ \ S4, μ_i p.1 * μ_i p.2 = 1 - (μ_i u0 + μ_i v0) ^ 2 := by
              have htot : ∑ p : Fin N × Fin N, μ_i p.1 * μ_i p.2 = 1 := by
                rw [Fintype.sum_prod_type]
                calc
                  ∑ x : Fin N, ∑ y : Fin N, μ_i x * μ_i y
                      = ∑ x : Fin N, μ_i x * ∑ y : Fin N, μ_i y :=
                        Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
                  _ = 1 := by simp [hμ_i.2]
              have hS4_p : ∑ p ∈ S4, μ_i p.1 * μ_i p.2 = (μ_i u0 + μ_i v0) ^ 2 := by
                dsimp [S4]
                rw [Finset.sum_insert (by simp [h12, h13, h14]),
                  Finset.sum_insert (by simp [h23, h24]),
                  Finset.sum_insert (by simp [h34]),
                  Finset.sum_singleton]
                ring
              have hsp := Finset.sum_sdiff (Finset.subset_univ S4) (f := fun p : Fin N × Fin N =>
                μ_i p.1 * μ_i p.2)
              linarith
            have hcomp_lb : -(1 - (μ_i u0 + μ_i v0) ^ 2) * (B_int : ℝ) ≤
                ∑ p ∈ Finset.univ \ S4, f p := by
              have hpt : ∀ p ∈ Finset.univ \ S4, -(B_int : ℝ) * (μ_i p.1 * μ_i p.2) ≤ f p := by
                intro p _
                have hWb : -(B_int : ℝ) ≤ (W₀ (cycSub hM (proj p.1) (proj p.2)) : ℝ) := by
                  exact_mod_cast (abs_le.mp (hW_bound (cycSub hM (proj p.1) (proj p.2)))).1
                have hnn : 0 ≤ μ_i p.1 * μ_i p.2 := mul_nonneg (hμ_i.1 p.1) (hμ_i.1 p.2)
                dsimp [f]
                nlinarith
              calc
                -(1 - (μ_i u0 + μ_i v0) ^ 2) * (B_int : ℝ)
                    = -(B_int : ℝ) * ∑ p ∈ Finset.univ \ S4, μ_i p.1 * μ_i p.2 := by
                      rw [hcomp_prob]; ring
                _ = ∑ p ∈ Finset.univ \ S4, -(B_int : ℝ) * (μ_i p.1 * μ_i p.2) := by
                      rw [Finset.mul_sum]
                _ ≤ ∑ p ∈ Finset.univ \ S4, f p := Finset.sum_le_sum hpt
            let r_rem : ℝ := μ_i u0 * μ_i v0 - t_mass ^ 2
            have hr_nn : 0 ≤ r_rem := by
              have htu : t_mass ≤ μ_i u0 := min_le_left _ _
              have htv : t_mass ≤ μ_i v0 := min_le_right _ _
              dsimp [r_rem]
              nlinarith [ht0]
            have hsq_ge : 4 * t_mass ^ 2 + 2 * r_rem ≤ (μ_i u0 + μ_i v0) ^ 2 := by
              have h1 : 0 ≤ (μ_i u0 - μ_i v0) ^ 2 := sq_nonneg _
              dsimp [r_rem]
              linarith
            have hrW : -2 * r_rem * (B_int : ℝ) ≤ 2 * r_rem * W_uv := by
              nlinarith [hW_b.1, hr_nn]
            have hB_nn : (0 : ℝ) ≤ (B_int : ℝ) := Nat.cast_nonneg _
            have hcomp_2 :
                -(1 - (4 * t_mass ^ 2 + 2 * r_rem)) * (B_int : ℝ) ≤
                  -(1 - (μ_i u0 + μ_i v0) ^ 2) * (B_int : ℝ) := by
              have hmulB := mul_le_mul_of_nonneg_right hsq_ge hB_nn
              linarith
            calc
              2 * t_mass ^ 2 * W_uv - (1 - 4 * t_mass ^ 2) * (B_int : ℝ)
                  = 2 * t_mass ^ 2 * W_uv - 2 * r_rem * (B_int : ℝ) -
                      (1 - (4 * t_mass ^ 2 + 2 * r_rem)) * (B_int : ℝ) := by ring
              _ ≤ 2 * t_mass ^ 2 * W_uv + 2 * r_rem * W_uv -
                      (1 - (4 * t_mass ^ 2 + 2 * r_rem)) * (B_int : ℝ) := by linarith [hrW]
              _ = 2 * (μ_i u0 * μ_i v0) * W_uv -
                      (1 - (4 * t_mass ^ 2 + 2 * r_rem)) * (B_int : ℝ) := by
                    dsimp [r_rem]; ring
              _ ≤ 2 * (μ_i u0 * μ_i v0) * W_uv +
                      (-(1 - (μ_i u0 + μ_i v0) ^ 2) * (B_int : ℝ)) := by linarith [hcomp_2]
              _ ≤ (∑ p ∈ S4, f p) + ∑ p ∈ Finset.univ \ S4, f p := by
                    rw [hS4_sum]; exact add_le_add le_rfl hcomp_lb
              _ = EW := hEW_eq.symm
          have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
          have hB_nn : (0 : ℝ) ≤ (B_int : ℝ) := Nat.cast_nonneg _
          have hJ5B_R : 5 * (B_int : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ5B
          have hend := sparse_cyclic_endpoint_ineq_12_3 (J : ℝ) (B_int : ℝ) t_mass W_uv EW
            ht0 ht1 hB_nn hJ5B_R hW_b hEW_lb
          have hhq_le : h_q T_cyc μ_i q ≤ t_mass * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) := by
            have h1A : 1 < T_cyc.A := Nat.one_lt_two
            have hc_0 :
                ∑ x : Fin N, μ_i x * (T_cyc.c x q ⟨0, T_cyc.hA⟩ : ℝ) =
                  μ_i u0 * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) := by
              have hterm : ∀ x : Fin N,
                  μ_i x * (T_cyc.c x q ⟨0, T_cyc.hA⟩ : ℝ) =
                    if x = u0 then μ_i u0 * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) else 0 := by
                intro x
                have hc_eq : T_cyc.c x q ⟨0, T_cyc.hA⟩ =
                    if x = u0 then sparseCycDist h J W₀ u0 v0 else 0 := rfl
                rw [hc_eq]
                by_cases hx : x = u0
                · subst hx
                  simp only [↓reduceIte]
                  dsimp [sparseCycDist]
                  simp only [huv, ↓reduceIte]
                  dsimp [W_uv, u0, v0]
                  push_cast; rfl
                · simp only [hx, ↓reduceIte, Rat.cast_zero, mul_zero]
              simp_rw [hterm, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            have hc_1 :
                ∑ x : Fin N, μ_i x * (T_cyc.c x q ⟨1, h1A⟩ : ℝ) =
                  μ_i v0 * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) := by
              have hterm : ∀ x : Fin N,
                  μ_i x * (T_cyc.c x q ⟨1, h1A⟩ : ℝ) =
                    if x = v0 then μ_i v0 * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) else 0 := by
                intro x
                have hc_eq : T_cyc.c x q ⟨1, h1A⟩ =
                    if x = v0 then sparseCycDist h J W₀ u0 v0 else 0 := rfl
                rw [hc_eq]
                by_cases hx : x = v0
                · subst hx
                  simp only [↓reduceIte]
                  dsimp [sparseCycDist]
                  simp only [huv, ↓reduceIte]
                  dsimp [W_uv, u0, v0]
                  push_cast; rfl
                · simp only [hx, ↓reduceIte, Rat.cast_zero, mul_zero]
              simp_rw [hterm, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            have hle0 : h_q T_cyc μ_i q ≤ μ_i u0 * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) := by
              rw [← hc_0]
              exact Finset.inf'_le _ (Finset.mem_univ (⟨0, T_cyc.hA⟩ : Fin T_cyc.A))
            have hle1 : h_q T_cyc μ_i q ≤ μ_i v0 * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) := by
              rw [← hc_1]
              exact Finset.inf'_le _ (Finset.mem_univ (⟨1, h1A⟩ : Fin T_cyc.A))
            rcases le_total (μ_i u0) (μ_i v0) with hle | hle
            · have : t_mass = μ_i u0 := min_eq_left hle
              rwa [this]
            · have : t_mass = μ_i v0 := min_eq_right hle
              rwa [this]
          have hdiv_end : t_mass * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) ≤
              1 / 4 + EW / (2 * (J : ℝ)) := by
            have hmul : 2 * t_mass * ((J : ℝ) + W_uv) ≤ (J : ℝ) + 2 * EW := by linarith [hend.2]
            have h1 : t_mass * ((1 / 2 : ℝ) + W_uv / (2 * (J : ℝ))) =
                (2 * t_mass * ((J : ℝ) + W_uv)) / (4 * (J : ℝ)) := by
              field [hJ_posR.ne']
            have h2 : 1 / 4 + EW / (2 * (J : ℝ)) = ((J : ℝ) + 2 * EW) / (4 * (J : ℝ)) := by
              field [hJ_posR.ne']
            rw [h1, h2]
            exact div_le_div_of_nonneg_right hmul (by positivity)
          exact le_trans hhq_le hdiv_end

private lemma sparse_cyclic_upper_step_b (h J : ℕ) (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (W₀ : Fin (2 ^ h) → ℤ) (B_int : ℕ) (hJ5B : 5 * B_int ≤ J)
    (hW_zero : W₀ 0 = 0)
    (hW_symm : ∀ d : Fin (2 ^ h), W₀ (cycNeg (pow_pos (by decide) h) d) = W₀ d)
    (hW_bound : ∀ d : Fin (2 ^ h), |W₀ d| ≤ (B_int : ℤ))
    (b' : ℕ+) (F' : Finset (Word (2 ^ h) b'.1)) (hF' : F'.Nonempty)
    (hF'_psi : cycPsi (pow_pos (by decide) h) W₀ F' ≤ 0) :
    let T_cyc := sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound
    (K_J T_cyc b' (1 / 4) (by norm_num) : ℝ) ≤
      ((1 + Real.log (((2 ^ (h + J) : ℕ) : ℝ) ^ b'.1)) *
        (((2 ^ h : ℕ) : ℝ) ^ b'.1) / (F'.card : ℝ)) + 1 := by
    classical
    intro T_cyc
    let M : ℕ := 2 ^ h
    have hM : 0 < M := pow_pos (by decide) h
    let N : ℕ := 2 ^ (h + J)
    have hN : 0 < N := pow_pos (by decide) (h + J)
    let proj : Fin N → Fin M := fun z => ⟨z.1 % M, Nat.mod_lt _ hM⟩
    let F_full : Word M b'.1 → Finset (Word N b'.1) := fun c =>
      Finset.univ.filter (fun z => ∃ u ∈ F', ∀ i, proj (z i) = cycAdd hM (c i) (u i))
    have hfeas : ∀ c : Word M b'.1,
        ∃ dec : JDecoder T_cyc b'.1, IsJFeasible T_cyc b' (1 / 4) (F_full c) dec := by
      intro c
      by_cases hne_c : (F_full c).Nonempty
      · rw [posterior_risk_1_2_J T_cyc b' (1 / 4) (F_full c) hne_c]
        intro μ hμ hsupp
        have hpair_W : ∀ z z' : Word N b'.1, z ∈ F_full c → z' ∈ F_full c →
            ∑ i : Fin b'.1, (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) ≤ 0 := by
          intro z z' hz hz'
          obtain ⟨u, huF, hu_eq⟩ := (Finset.mem_filter.mp hz).2
          obtain ⟨v, hvF, hv_eq⟩ := (Finset.mem_filter.mp hz').2
          have hsub_eq : ∀ i : Fin b'.1,
              cycSub hM (proj (z i)) (proj (z' i)) = cycSub hM (u i) (v i) := by
            intro i
            rw [hu_eq i, hv_eq i]
            exact cycSub_cycAdd hM (c i) (u i) (v i)
          simp_rw [hsub_eq]
          have hle_psi :
              ∑ i : Fin b'.1, (W₀ (cycSub hM (u i) (v i)) : ℝ) ≤ cycPsi hM W₀ F' :=
            le_cycPsi hM W₀ hF' huF hvF
          exact le_trans hle_psi hF'_psi
        have hEW_sum_le0 :
            ∑ i : Fin b'.1,
              ∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) ≤ 0 := by
          rw [Finset.sum_comm]
          have hswap2 :
              ∑ z : Word N b'.1, ∑ i : Fin b'.1, ∑ z' : Word N b'.1,
                  μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) =
                ∑ z : Word N b'.1, ∑ z' : Word N b'.1, μ z * μ z' *
                  ∑ i : Fin b'.1, (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ) := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun z' _ => (Finset.mul_sum _ _ _).symm)
          rw [hswap2]
          refine Finset.sum_nonpos (fun z _ => Finset.sum_nonpos (fun z' _ => ?_))
          by_cases hz : z ∈ F_full c
          · by_cases hz' : z' ∈ F_full c
            · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hμ.1 z) (hμ.1 z'))
                (hpair_W z z' hz hz')
            · simp [hsupp z' hz']
          · simp [hsupp z hz]
        have hg_bound : ∀ i : Fin b'.1,
            g T_cyc (fun x => ∑ z : Word N b'.1, if z i = x then μ z else 0) ≤
              1 / 4 + (∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)) /
                (2 * (J : ℝ)) := by
          intro i
          have hb0 := sparse_cyclic_upper_coord_bound h J hh hJ W₀ B_int hJ5B
            hW_zero hW_symm hW_bound b' μ hμ i
          refine le_trans (le_of_eq (congrArg (g T_cyc) (funext (fun x =>
            Finset.sum_congr rfl (fun z _ => by
              split_ifs <;> rfl))))) hb0
        have h_goal_step :
            ∑ i : Fin b'.1, g T_cyc (fun x => ∑ z : Word N b'.1, if z i = x then μ z else 0) ≤
              (b'.1 : ℝ) * ((1 / 4 : ℚ) : ℝ) := by
          calc
            ∑ i : Fin b'.1, g T_cyc (fun x => ∑ z : Word N b'.1, if z i = x then μ z else 0)
                ≤ ∑ i : Fin b'.1, (1 / 4 + (∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                    μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)) /
                    (2 * (J : ℝ))) := Finset.sum_le_sum (fun i _ => hg_bound i)
            _ = (b'.1 : ℝ) * (1 / 4 : ℝ) + (∑ i : Fin b'.1,
                  ∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                    μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)) /
                    (2 * (J : ℝ)) := by
                  simp_rw [div_eq_mul_inv]
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                    ← Finset.sum_mul]
            _ ≤ (b'.1 : ℝ) * ((1 / 4 : ℚ) : ℝ) + 0 := by
                  have hdiv0 : (∑ i : Fin b'.1, ∑ z : Word N b'.1, ∑ z' : Word N b'.1,
                      μ z * μ z' * (W₀ (cycSub hM (proj (z i)) (proj (z' i))) : ℝ)) /
                      (2 * (J : ℝ)) ≤ 0 :=
                    div_nonpos_of_nonpos_of_nonneg hEW_sum_le0 (by positivity)
                  push_cast
                  linarith
            _ = (b'.1 : ℝ) * ((1 / 4 : ℚ) : ℝ) := add_zero _
        refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) h_goal_step
        exact le_of_eq (congrArg (g T_cyc) (funext (fun x =>
          Finset.sum_congr rfl (fun z _ => by split_ifs <;> first | rfl | contradiction))))
      · refine ⟨fun _ _ => diracSimplex T_cyc.hA ⟨0, T_cyc.hA⟩, fun z hz => ?_⟩
        exact False.elim (hne_c ⟨z, hz⟩)
    let P_cov : ℝ := (F'.card : ℝ) / ((M : ℝ) ^ b'.1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hF'_pos : (0 : ℝ) < (F'.card : ℝ) := Nat.cast_pos.mpr hF'.card_pos
    have hP_pos : 0 < P_cov := div_pos hF'_pos (pow_pos hM_pos _)
    have hP_le : P_cov ≤ 1 := by
      dsimp [P_cov]
      rw [div_le_one (pow_pos hM_pos _)]
      have h1 : F'.card ≤ Fintype.card (Word M b'.1) := Finset.card_le_univ _
      have h2 : Fintype.card (Word M b'.1) = M ^ b'.1 := by
        simp only [Fintype.card_fun, Fintype.card_fin]
      rw [h2] at h1
      exact_mod_cast h1
    let π_c : Word M b'.1 → ℝ := fun _ => ((M : ℝ) ^ b'.1)⁻¹
    have hπ_nn : ∀ c, 0 ≤ π_c c := fun _ => inv_nonneg.mpr (pow_nonneg hM_pos.le _)
    have hπ_sum : ∑ c : Word M b'.1, π_c c = 1 := by
      have hcard : Fintype.card (Word M b'.1) = M ^ b'.1 := by
        simp only [Fintype.card_fun, Fintype.card_fin]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
      exact mul_inv_cancel₀ (pow_pos hM_pos _).ne'
    have hcov_pt : ∀ z ∈ (Finset.univ : Finset (Word N b'.1)),
        P_cov ≤ ∑ c : Word M b'.1, if z ∈ F_full c then π_c c else 0 := by
      intro z _
      let g_z : Word M b'.1 → Word M b'.1 := fun u i => cycSub hM (proj (z i)) (u i)
      have hg_inj : Function.Injective g_z := by
        intro u₁ u₂ heq
        funext i
        exact cycSub_inj_right hM (proj (z i)) (u₁ i) (u₂ i) (congrFun heq i)
      have hsub_mem : ∀ c ∈ Finset.image g_z F', z ∈ F_full c := by
        intro c hc
        obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, u, huF, fun i => ?_⟩
        exact ((cycAdd_eq_iff_cycSub hM (g_z u i) (u i) (proj (z i))).mpr rfl).symm
      have hle_sum : ∑ c ∈ Finset.image g_z F', π_c c ≤
          ∑ c : Word M b'.1, if z ∈ F_full c then π_c c else 0 := by
        calc
          ∑ c ∈ Finset.image g_z F', π_c c
              = ∑ c ∈ Finset.image g_z F', if z ∈ F_full c then π_c c else 0 :=
                Finset.sum_congr rfl (fun c hc => by simp [hsub_mem c hc])
          _ ≤ ∑ c : Word M b'.1, if z ∈ F_full c then π_c c else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun c _ _ => by by_cases hmem : z ∈ F_full c <;> simp [hmem, hπ_nn c])
      have himg_eq : ∑ c ∈ Finset.image g_z F', π_c c = P_cov := by
        rw [Finset.sum_const, Finset.card_image_of_injective _ hg_inj, nsmul_eq_mul]
        dsimp [π_c, P_cov]
        ring
      linarith
    let K : ℕ := Nat.ceil ((1 + Real.log ((N : ℝ) ^ b'.1)) / P_cov)
    have hK_ineq : ((Finset.univ : Finset (Word N b'.1)).card : ℝ) * (1 - P_cov) ^ K < 1 := by
      have hcard_eq : (Finset.univ : Finset (Word N b'.1)).card = N ^ b'.1 := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rw [hcard_eq]
      have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ b'.1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact one_le_pow₀ this
      have h1m_nn : 0 ≤ 1 - P_cov := sub_nonneg.mpr hP_le
      have h1m_exp : 1 - P_cov ≤ Real.exp (-P_cov) := by
        have := Real.add_one_le_exp (-P_cov)
        linarith
      have hpow_exp : (1 - P_cov) ^ K ≤ Real.exp (-((K : ℝ) * P_cov)) := by
        calc
          (1 - P_cov) ^ K ≤ (Real.exp (-P_cov)) ^ K := pow_le_pow_left₀ h1m_nn h1m_exp K
          _ = Real.exp ((K : ℝ) * (-P_cov)) := (Real.exp_nat_mul (-P_cov) K).symm
          _ = Real.exp (-((K : ℝ) * P_cov)) := by ring_nf
      have hK_ge : 1 + Real.log ((N : ℝ) ^ b'.1) ≤ (K : ℝ) * P_cov := by
        have hceil := Nat.le_ceil ((1 + Real.log ((N : ℝ) ^ b'.1)) / P_cov)
        exact (div_le_iff₀ hP_pos).mp hceil
      have hexp_lt : Real.exp (-((K : ℝ) * P_cov)) < ((N : ℝ) ^ b'.1)⁻¹ := by
        have hlt : -((K : ℝ) * P_cov) < -Real.log ((N : ℝ) ^ b'.1) := by linarith
        have h2 := Real.exp_strictMono hlt
        have hexp_r : Real.exp (-Real.log ((N : ℝ) ^ b'.1)) = ((N : ℝ) ^ b'.1)⁻¹ := by
          rw [Real.exp_neg]
          congr 1
          exact Real.exp_log (pow_pos (by exact_mod_cast hN) _)
        exact h2.trans_eq hexp_r
      have hprod_lt : ((N : ℝ) ^ b'.1) * Real.exp (-((K : ℝ) * P_cov)) < 1 := by
        have h1 := mul_lt_mul_of_pos_left hexp_lt (by positivity : 0 < (N : ℝ) ^ b'.1)
        rw [mul_inv_cancel₀ (by positivity)] at h1
        exact h1
      have hcast_eq : ((N ^ b'.1 : ℕ) : ℝ) = (N : ℝ) ^ b'.1 := by push_cast; rfl
      rw [hcast_eq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_exp (by positivity)) hprod_lt
    obtain ⟨f, hf⟩ := greedy_cover_of_weighted_sets Finset.univ F_full π_c hπ_nn hπ_sum
      P_cov hP_pos hP_le hcov_pt K hK_ineq
    have hK_pos : 0 < K := by
      refine Nat.ceil_pos.mpr (div_pos ?_ hP_pos)
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ b'.1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact one_le_pow₀ this
      linarith [Real.log_nonneg h1]
    have hcov_K : HasJCoverSize T_cyc b' (1 / 4) K :=
      ⟨hK_pos, fun k => F_full (f k), fun z => hf z (Finset.mem_univ z), fun k => hfeas (f k)⟩
    have hKJ_le : K_J T_cyc b' (1 / 4) (by norm_num) ≤ K := by
      by_cases hle : K ≤ T_cyc.X ^ b'.1
      · exact Nat.find_min' (exists_exact_J_cover T_cyc b' (1 / 4) (by norm_num)) ⟨hle, hcov_K⟩
      · exact le_trans (K_J_spec T_cyc b' (1 / 4) (by norm_num)).1 (le_of_not_ge hle)
    have hceil_lt : (K : ℝ) < (1 + Real.log ((N : ℝ) ^ b'.1)) / P_cov + 1 := by
      refine Nat.ceil_lt_add_one (div_nonneg ?_ hP_pos.le)
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ b'.1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact one_le_pow₀ this
      linarith [Real.log_nonneg h1]
    have hK_ub : (K : ℝ) ≤ ((1 + Real.log ((N : ℝ) ^ b'.1)) * ((M : ℝ) ^ b'.1) /
        (F'.card : ℝ)) + 1 := by
      have hdiv : (1 + Real.log ((N : ℝ) ^ b'.1)) / P_cov =
          (1 + Real.log ((N : ℝ) ^ b'.1)) * ((M : ℝ) ^ b'.1) / (F'.card : ℝ) := by
        dsimp [P_cov]
        field_simp [hF'_pos.ne', (pow_pos hM_pos _).ne']
      linarith
    exact le_trans (by exact_mod_cast hKJ_le) hK_ub

/-- Achievability `(12.3)` for `sparseCyclicTable`: `R_J(T_cyc, 1/4) ≤ h - A_W`. -/
theorem sparse_cyclic_upper_12_3 (h J : ℕ) (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (W₀ : Fin (2 ^ h) → ℤ) (B_int : ℕ) (hB : 1 ≤ B_int) (hJ5B : 5 * B_int ≤ J)
    (hW_zero : W₀ 0 = 0)
    (hW_symm : ∀ d : Fin (2 ^ h), W₀ (cycNeg (pow_pos (by decide) h) d) = W₀ d)
    (hW_bound : ∀ d : Fin (2 ^ h), |W₀ d| ≤ (B_int : ℤ)) :
    let T_cyc := sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound
    R_J T_cyc (1 / 4) (by norm_num) ≤ (h : ℝ) - cycAW h W₀ := by
  classical
  let _ := hB
  intro T_cyc
  let M : ℕ := 2 ^ h
  have hM : 0 < M := pow_pos (by decide) h
  let N : ℕ := 2 ^ (h + J)
  have hN : 0 < N := pow_pos (by decide) (h + J)
  have hstep_b : ∀ (b' : ℕ+) (F' : Finset (Word M b'.1)), F'.Nonempty →
      cycPsi hM W₀ F' ≤ 0 →
      (K_J T_cyc b' (1 / 4) (by norm_num) : ℝ) ≤
        ((1 + Real.log ((N : ℝ) ^ b'.1)) * ((M : ℝ) ^ b'.1) / (F'.card : ℝ)) + 1 :=
    fun b' F' hF' hF'_psi =>
      sparse_cyclic_upper_step_b h J hh hJ W₀ B_int hJ5B hW_zero hW_symm hW_bound
        b' F' hF' hF'_psi
  have hRJ_eps : ∀ (b : ℕ+) (F : Finset (Word M b.1)), F.Nonempty →
      cycPsi hM W₀ F ≤ 0 →
      R_J T_cyc (1 / 4) (by norm_num) ≤ (h : ℝ) - log2 (F.card : ℝ) / (b.1 : ℝ) := by
    intro b F hF hF_psi
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    let A0 : ℝ := 2 + (b.1 : ℝ) * Real.log (N : ℝ)
    have hA0_pos : 0 < A0 := by dsimp [A0]; positivity
    obtain ⟨K0, hK0⟩ := exists_nat_gt (((2 * A0 / (ε * (b.1 : ℝ) * Real.log 2)) + 2) ^ 2)
    let k : ℕ+ := ⟨K0 + 1, Nat.succ_pos K0⟩
    have hkR_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr k.2
    have hk_ge_1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast k.2
    let kb : ℕ+ := k * b
    let e_kb := blockWordEquiv M k.1 b.1 b.2
    let Fk : Finset (Word M kb.1) :=
      Finset.image e_kb (Fintype.piFinset (fun _ : Fin k.1 => F))
    have hFk_ne : Fk.Nonempty := by
      let u0 := hF.choose
      refine ⟨e_kb (fun _ => u0), Finset.mem_image.mpr ⟨fun _ => u0, ?_, rfl⟩⟩
      exact Fintype.mem_piFinset.mpr (fun _ => hF.choose_spec)
    have hFk_card : Fk.card = F.card ^ k.1 := by
      calc
        Fk.card = (Finset.image e_kb (Fintype.piFinset (fun _ : Fin k.1 => F))).card := rfl
        _ = (Fintype.piFinset (fun _ : Fin k.1 => F)).card :=
            Finset.card_image_of_injective _ e_kb.injective
        _ = F.card ^ k.1 := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
    have hFk_psi : cycPsi hM W₀ Fk ≤ 0 := by
      refine cycPsi_le_of_forall hM W₀ hFk_ne (fun u1 hu1 u2 hu2 => ?_)
      obtain ⟨w1, hw1, hpw1⟩ := Finset.mem_image.mp hu1
      obtain ⟨w2, hw2, hpw2⟩ := Finset.mem_image.mp hu2
      rw [← hpw1, ← hpw2]
      have hsplit :
          ∑ i : Fin kb.1, (W₀ (cycSub hM (e_kb w1 i) (e_kb w2 i)) : ℝ) =
            ∑ r : Fin k.1, ∑ j : Fin b.1, (W₀ (cycSub hM (w1 r j) (w2 r j)) : ℝ) := by
        let e_prod : Fin k.1 × Fin b.1 ≃ Fin kb.1 :=
          finProdFinEquiv.trans (Equiv.cast (congrArg Fin (PNat.mul_coe k b).symm))
        rw [← Equiv.sum_comp e_prod, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => ?_))
        have heq : e_kb w1 (e_prod (r, j)) = w1 r j ∧ e_kb w2 (e_prod (r, j)) = w2 r j := by
          constructor <;> exact blockWordEquiv_apply b.2 _ r j
        rw [heq.1, heq.2]
      rw [hsplit]
      refine Finset.sum_nonpos (fun r _ => ?_)
      have hw1r : w1 r ∈ F := (Fintype.mem_piFinset.mp hw1) r
      have hw2r : w2 r ∈ F := (Fintype.mem_piFinset.mp hw2) r
      have hle_psi : ∑ j : Fin b.1, (W₀ (cycSub hM (w1 r j) (w2 r j)) : ℝ) ≤ cycPsi hM W₀ F :=
        le_cycPsi hM W₀ hF hw1r hw2r
      exact le_trans hle_psi hF_psi
    have hK_ub := hstep_b kb Fk hFk_ne hFk_psi
    have hbdd : BddBelow (Set.range (fun b' : ℕ+ =>
        log2 (K_J T_cyc b' (1 / 4) (by norm_num) : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T_cyc b' _ _))
          (Nat.cast_nonneg _)⟩
    have hRJ_le_kb := ciInf_le hbdd kb
    have hKJ_pos : (0 : ℝ) < (K_J T_cyc kb (1 / 4) (by norm_num) : ℝ) :=
      Nat.cast_pos.mpr (K_J_ge_one T_cyc kb _ _)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hF_le_M : (F.card : ℝ) ≤ (M : ℝ) ^ b.1 := by
      have h1 : F.card ≤ Fintype.card (Word M b.1) := Finset.card_le_univ _
      have h2 : Fintype.card (Word M b.1) = M ^ b.1 := by
        simp only [Fintype.card_fun, Fintype.card_fin]
      rw [h2] at h1
      exact_mod_cast h1
    have hFk_pos : (0 : ℝ) < (Fk.card : ℝ) := Nat.cast_pos.mpr hFk_ne.card_pos
    have hpow_ge1 : (1 : ℝ) ≤ ((M : ℝ) ^ kb.1) / (Fk.card : ℝ) := by
      rw [one_le_div hFk_pos, hFk_card]
      have hkb_eq : kb.1 = k.1 * b.1 := PNat.mul_coe k b
      rw [hkb_eq, mul_comm k.1 b.1, pow_mul]
      have : ((F.card ^ k.1 : ℕ) : ℝ) = (F.card : ℝ) ^ k.1 := by push_cast; rfl
      rw [this]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hF_le_M k.1
    have hlin_le : (1 + Real.log ((N : ℝ) ^ kb.1)) * ((M : ℝ) ^ kb.1) / (Fk.card : ℝ) + 1 ≤
        (A0 * (k.1 : ℝ)) * (((M : ℝ) ^ kb.1) / (Fk.card : ℝ)) := by
      have hlog_eq : Real.log ((N : ℝ) ^ kb.1) = (k.1 : ℝ) * ((b.1 : ℝ) * Real.log (N : ℝ)) := by
        rw [Real.log_pow]
        have hkb_eq : (kb.1 : ℝ) = (k.1 : ℝ) * (b.1 : ℝ) := by
          rw [show kb.1 = k.1 * b.1 from PNat.mul_coe k b, Nat.cast_mul]
        rw [hkb_eq]; ring
      have h12 : 1 + Real.log ((N : ℝ) ^ kb.1) + 1 ≤ A0 * (k.1 : ℝ) := by
        rw [hlog_eq]
        dsimp [A0]
        nlinarith [hk_ge_1]
      calc
        (1 + Real.log ((N : ℝ) ^ kb.1)) * ((M : ℝ) ^ kb.1) / (Fk.card : ℝ) + 1
            = (1 + Real.log ((N : ℝ) ^ kb.1)) * (((M : ℝ) ^ kb.1) / (Fk.card : ℝ)) + 1 := by
              rw [mul_div_assoc]
        _ ≤ (1 + Real.log ((N : ℝ) ^ kb.1)) * (((M : ℝ) ^ kb.1) / (Fk.card : ℝ)) +
                1 * (((M : ℝ) ^ kb.1) / (Fk.card : ℝ)) :=
              add_le_add le_rfl (le_mul_of_one_le_right zero_le_one hpow_ge1)
        _ = (1 + Real.log ((N : ℝ) ^ kb.1) + 1) * (((M : ℝ) ^ kb.1) / (Fk.card : ℝ)) := by ring
        _ ≤ (A0 * (k.1 : ℝ)) * (((M : ℝ) ^ kb.1) / (Fk.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
    have hlogK := log2_le_log2 hKJ_pos (le_trans hK_ub hlin_le)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [log2_mul_add (mul_pos hA0_pos hkR_pos) (div_pos (pow_pos hM_pos _) hFk_pos),
      log2_div_sub (pow_pos hM_pos _) hFk_pos, log2_pow_eq hM_pos kb.1,
      show log2 (M : ℝ) = (h : ℝ) by
        have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
        dsimp [M]; rw [hcast, log2_pow_eq (by norm_num) h, log2_two, mul_one]] at hlogK
    have hkb_pos : (0 : ℝ) < (kb.1 : ℝ) := Nat.cast_pos.mpr kb.2
    have hdiv := div_le_div_of_nonneg_right hlogK hkb_pos.le
    have hkb_eq : (kb.1 : ℝ) = (k.1 : ℝ) * (b.1 : ℝ) := by
      rw [show kb.1 = k.1 * b.1 from PNat.mul_coe k b, Nat.cast_mul]
    have hlogFk : log2 (Fk.card : ℝ) / (kb.1 : ℝ) = log2 (F.card : ℝ) / (b.1 : ℝ) := by
      rw [hFk_card, hkb_eq]
      have hcast : ((F.card ^ k.1 : ℕ) : ℝ) = (F.card : ℝ) ^ k.1 := by push_cast; rfl
      rw [hcast, log2_pow_eq (Nat.cast_pos.mpr hF.card_pos) k.1]
      field_simp [hkR_pos.ne', hb_pos.ne']
    have hsqrt_gt : 2 * A0 / (ε * (b.1 : ℝ) * Real.log 2) + 2 < Real.sqrt (k.1 : ℝ) := by
      have hk_gt : ((2 * A0 / (ε * (b.1 : ℝ) * Real.log 2)) + 2) ^ 2 < (k.1 : ℝ) := by
        have : (K0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast Nat.lt_succ_self K0
        linarith [hK0]
      have hnn : 0 ≤ 2 * A0 / (ε * (b.1 : ℝ) * Real.log 2) + 2 := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hk_gt
    have hsqrt_pos : 0 < Real.sqrt (k.1 : ℝ) := Real.sqrt_pos.mpr hkR_pos
    have hlog_err : log2 (A0 * (k.1 : ℝ)) / (kb.1 : ℝ) ≤ ε := by
      have hAk_ge1 : 1 ≤ A0 * (k.1 : ℝ) := by
        have hA2 : 2 ≤ A0 := by
          dsimp [A0]
          linarith [mul_nonneg hb_pos.le hlogN_nn]
        calc
          (1 : ℝ) ≤ 2 * 1 := by norm_num
          _ ≤ A0 * (k.1 : ℝ) := mul_le_mul hA2 hk_ge_1 zero_le_one (by linarith)
      have hlog_sq : Real.log (A0 * (k.1 : ℝ)) ≤ 2 * Real.sqrt (A0 * (k.1 : ℝ)) := by
        have hsq := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hAk_ge1)
        have heq : Real.log (A0 * (k.1 : ℝ)) = 2 * Real.log (Real.sqrt (A0 * (k.1 : ℝ))) := by
          have h1 : A0 * (k.1 : ℝ) = (Real.sqrt (A0 * (k.1 : ℝ))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
          conv_lhs => rw [h1, Real.log_pow]
          ring
        linarith [Real.log_le_sub_one_of_pos hsq]
      have hrtA : Real.sqrt A0 ≤ A0 := by
        have hA1 : 1 ≤ A0 := by dsimp [A0]; linarith [mul_nonneg hb_pos.le hlogN_nn]
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have hlog_ub : Real.log (A0 * (k.1 : ℝ)) ≤ 2 * A0 * Real.sqrt (k.1 : ℝ) := by
        rw [Real.sqrt_mul hA0_pos.le] at hlog_sq
        have h1 : 2 * (Real.sqrt A0 * Real.sqrt (k.1 : ℝ)) ≤ 2 * (A0 * Real.sqrt (k.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrtA hsqrt_pos.le) (by norm_num)
        linarith
      have hk_sq : (k.1 : ℝ) = Real.sqrt (k.1 : ℝ) * Real.sqrt (k.1 : ℝ) :=
        (Real.mul_self_sqrt hkR_pos.le).symm
      calc
        log2 (A0 * (k.1 : ℝ)) / (kb.1 : ℝ)
            = Real.log (A0 * (k.1 : ℝ)) / (Real.log 2 * (k.1 : ℝ) * (b.1 : ℝ)) := by
              unfold log2; rw [hkb_eq]; ring
        _ ≤ (2 * A0 * Real.sqrt (k.1 : ℝ)) / (Real.log 2 * (k.1 : ℝ) * (b.1 : ℝ)) :=
              div_le_div_of_nonneg_right hlog_ub (by positivity)
        _ = (2 * A0 / (Real.log 2 * (b.1 : ℝ))) / Real.sqrt (k.1 : ℝ) := by
              have h_den : Real.log 2 * (k.1 : ℝ) * (b.1 : ℝ) =
                  Real.log 2 * (Real.sqrt (k.1 : ℝ) * Real.sqrt (k.1 : ℝ)) * (b.1 : ℝ) := by
                rw [← hk_sq]
              rw [h_den]
              field_simp [hsqrt_pos.ne', log_two_pos.ne', hb_pos.ne']
        _ ≤ ε := by
              rw [div_le_iff₀ hsqrt_pos]
              have h1 : 2 * A0 / (ε * (b.1 : ℝ) * Real.log 2) ≤ Real.sqrt (k.1 : ℝ) := by linarith
              have h2 := mul_le_mul_of_nonneg_right h1
                (by positivity : 0 ≤ ε * (b.1 : ℝ) * Real.log 2)
              have h3 : (2 * A0 / (ε * (b.1 : ℝ) * Real.log 2)) * (ε * (b.1 : ℝ) * Real.log 2) =
                  2 * A0 := by
                field_simp [hε.ne', hb_pos.ne', log_two_pos.ne']
              rw [h3] at h2
              rw [div_le_iff₀ (mul_pos log_two_pos hb_pos)]
              linarith
    -- Simplify directly:
    have hfinal : log2 (K_J T_cyc kb (1 / 4) (by norm_num) : ℝ) / (kb.1 : ℝ) ≤
        ((h : ℝ) - log2 (F.card : ℝ) / (b.1 : ℝ)) + ε := by
      have hdiv2 : (log2 (A0 * (k.1 : ℝ)) + ((kb.1 : ℝ) * (h : ℝ) - log2 (Fk.card : ℝ))) /
          (kb.1 : ℝ) =
          log2 (A0 * (k.1 : ℝ)) / (kb.1 : ℝ) + ((h : ℝ) - log2 (Fk.card : ℝ) / (kb.1 : ℝ)) := by
        field [hkb_pos.ne']
      rw [hdiv2, hlogFk] at hdiv
      linarith
    calc
      R_J T_cyc (1 / 4) (by norm_num)
          = ⨅ b' : ℕ+, log2 (K_J T_cyc b' (1 / 4) (by norm_num) : ℝ) / (b'.1 : ℝ) := rfl
      _ ≤ log2 (K_J T_cyc kb (1 / 4) (by norm_num) : ℝ) / (kb.1 : ℝ) := hRJ_le_kb
      _ ≤ (h : ℝ) - log2 (F.card : ℝ) / (b.1 : ℝ) + ε := hfinal
  have hle_diff : cycAW h W₀ ≤ (h : ℝ) - R_J T_cyc (1 / 4) (by norm_num) := by
    refine csSup_le (cycAW_nonempty W₀ hW_zero) ?_
    rintro r ⟨b, F, hF, hpsi, rfl⟩
    linarith [hRJ_eps b F hF hpsi]
  linarith

/-- Converse `(12.3)` for `sparseCyclicTable`: `h - P_W - 2 ≤ R_J(T_cyc, 1/4)`. -/
theorem sparse_cyclic_lower_12_3 (h J : ℕ) (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (W₀ : Fin (2 ^ h) → ℤ) (B_int : ℕ) (hB : 1 ≤ B_int) (hJ5B : 5 * B_int ≤ J)
    (hW_zero : W₀ 0 = 0)
    (hW_symm : ∀ d : Fin (2 ^ h), W₀ (cycNeg (pow_pos (by decide) h) d) = W₀ d)
    (hW_bound : ∀ d : Fin (2 ^ h), |W₀ d| ≤ (B_int : ℤ)) :
    let T_cyc := sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound
    (h : ℝ) - cycPW h W₀ - 2 ≤ R_J T_cyc (1 / 4) (by norm_num) := by
  classical
  let _ := hB
  let _ := hW_symm
  intro T_cyc
  let M : ℕ := 2 ^ h
  have hM : 0 < M := pow_pos (by decide) h
  let N : ℕ := 2 ^ (h + J)
  have hN : 0 < N := pow_pos (by decide) (h + J)
  let proj : Fin N → Fin M := fun z => ⟨z.1 % M, Nat.mod_lt _ hM⟩
  have hblock_bound : ∀ b : ℕ+,
      (h : ℝ) - cycPW h W₀ - 2 - log2 ((J + 1 : ℕ) : ℝ) / (b.1 : ℝ) ≤
        log2 (K_J T_cyc b (1 / 4) (by norm_num) : ℝ) / (b.1 : ℝ) := by
    intro b
    let K := K_J T_cyc b (1 / 4) (by norm_num)
    obtain ⟨_, hK1, cov, hcov, hfeas⟩ := K_J_spec T_cyc b (1 / 4) (by norm_num)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hex_large : ∃ k0 : Fin K, (N ^ b.1 : ℝ) / (K : ℝ) ≤ ((cov k0).card : ℝ) := by
      by_contra hnone
      have hlt : ∀ k : Fin K, ((cov k).card : ℝ) < (N ^ b.1 : ℝ) / (K : ℝ) :=
        fun k => lt_of_not_ge (fun hge => hnone ⟨k, hge⟩)
      have hsum_cov : (N ^ b.1 : ℝ) ≤ ∑ k : Fin K, ((cov k).card : ℝ) := by
        have hsub : (Finset.univ : Finset (Word N b.1)) ⊆ Finset.univ.biUnion cov := by
          intro z _
          obtain ⟨k, hk⟩ := hcov z
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩
        have hcard_le : (Finset.univ : Finset (Word N b.1)).card ≤
            (Finset.univ.biUnion cov).card := Finset.card_le_card hsub
        have hbi_le : (Finset.univ.biUnion cov).card ≤ ∑ k : Fin K, (cov k).card :=
          Finset.card_biUnion_le
        have hcard_univ : (Finset.univ : Finset (Word N b.1)).card = N ^ b.1 := by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        rw [hcard_univ] at hcard_le
        exact_mod_cast le_trans hcard_le hbi_le
      have hsum_lt : ∑ k : Fin K, ((cov k).card : ℝ) < (N ^ b.1 : ℝ) := by
        calc
          ∑ k : Fin K, ((cov k).card : ℝ) < ∑ _k : Fin K, ((N ^ b.1 : ℝ) / (K : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK1⟩, Finset.mem_univ _⟩ (fun k _ => hlt k)
          _ = (K : ℝ) * ((N ^ b.1 : ℝ) / (K : ℝ)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = (N ^ b.1 : ℝ) := mul_div_cancel₀ _ hK_pos.ne'
      linarith
    obtain ⟨k0, hk0⟩ := hex_large
    let B : Finset (Word N b.1) := cov k0
    have hB_pos : 0 < (B.card : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hK_pos) hk0
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by
      by_contra h0
      have : B.card = 0 := by omega
      simp [this] at hB_pos)
    have hB_feas := hfeas k0
    let projW : Word N b.1 → Word M b.1 := fun z i => proj (z i)
    let fiber : Word M b.1 → Finset (Word N b.1) := fun u => B.filter (fun z => projW z = u)
    have hfiber_card_le : ∀ u : Word M b.1, (fiber u).card ≤ (2 ^ J) ^ b.1 := by
      intro u
      let tagW : Word N b.1 → Word (2 ^ J) b.1 := fun z i => ⟨(z i).1 / M, by
        have hNM : N = M * 2 ^ J := by dsimp [N, M]; rw [pow_add]
        have hlt' : (z i).1 < M * 2 ^ J := by rw [← hNM]; exact (z i).2
        exact Nat.div_lt_of_lt_mul hlt'⟩
      have hinj : Set.InjOn tagW (fiber u : Set (Word N b.1)) := by
        intro z₁ hz₁ z₂ hz₂ heq
        have hz1p : projW z₁ = u := (Finset.mem_filter.mp hz₁).2
        have hz2p : projW z₂ = u := (Finset.mem_filter.mp hz₂).2
        funext i
        ext
        have hdiv : (z₁ i).1 / M = (z₂ i).1 / M := congrArg Fin.val (congrFun heq i)
        have hmod : (z₁ i).1 % M = (z₂ i).1 % M := by
          have h1 : proj (z₁ i) = u i := congrFun hz1p i
          have h2 : proj (z₂ i) = u i := congrFun hz2p i
          exact congrArg Fin.val (h1.trans h2.symm)
        have h1 := Nat.div_add_mod (z₁ i).1 M
        have h2 := Nat.div_add_mod (z₂ i).1 M
        rw [← h1, ← h2, hdiv, hmod]
      have hcard_img : (Finset.image tagW (fiber u)).card = (fiber u).card :=
        Finset.card_image_of_injOn hinj
      have hcard_univ : (Finset.image tagW (fiber u)).card ≤ Fintype.card (Word (2 ^ J) b.1) :=
        Finset.card_le_univ _
      have hpow_card : Fintype.card (Word (2 ^ J) b.1) = (2 ^ J) ^ b.1 := by
        simp only [Fintype.card_fun, Fintype.card_fin]
      omega
    let deficit : Word M b.1 → ℝ := fun u =>
      (b.1 : ℝ) * (J : ℝ) - log2 ((fiber u).card : ℝ)
    have hpair_deficit : ∀ u v : Word M b.1, (fiber u).Nonempty → (fiber v).Nonempty →
        ∑ i : Fin b.1, (W₀ (cycSub hM (u i) (v i)) : ℝ) ≤
          (deficit u + deficit v) / 2 + (b.1 : ℝ) := by
      intro u v hu hv
      have hB_g := (posterior_risk_1_2_J T_cyc b (1 / 4) B hB_ne).mp hB_feas
      have hpair_pt : ∀ w ∈ fiber u, ∀ w' ∈ fiber v,
          ∑ i : Fin b.1, (W₀ (cycSub hM (u i) (v i)) : ℝ) ≤
            (J : ℝ) * ∑ i : Fin b.1, (if w i = w' i then (1 : ℝ) else 0) := by
        intro w hw w' hw'
        let μ : Word N b.1 → ℝ := fun z =>
          (1 / 2 : ℝ) * (if z = w then 1 else 0) + (1 / 2 : ℝ) * (if z = w' then 1 else 0)
        have hμ : IsProbDist μ := by
          refine ⟨fun z => by dsimp [μ]; split_ifs <;> norm_num, ?_⟩
          simp only [μ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          norm_num
        have hsupp : ∀ z, z ∉ B → μ z = 0 := by
          intro z hz
          have hzw : z ≠ w := fun he => hz (he ▸ (Finset.mem_filter.mp hw).1)
          have hzw' : z ≠ w' := fun he => hz (he ▸ (Finset.mem_filter.mp hw').1)
          simp [μ, hzw, hzw']
        have hsum_g := hB_g μ hμ hsupp
        have hwu : ∀ i : Fin b.1, proj (w i) = u i := fun i =>
          congrFun (Finset.mem_filter.mp hw).2 i
        have hw'v : ∀ i : Fin b.1, proj (w' i) = v i := fun i =>
          congrFun (Finset.mem_filter.mp hw').2 i
        let margμ : Fin b.1 → Fin N → ℝ := fun i x =>
          ∑ z : Word N b.1, @ite ℝ (z i = x) (instDecidableEqFin N (z i) x) (μ z) 0
        have hcoord_g : ∀ i : Fin b.1,
            (if w i = w' i then (0 : ℝ) else
              (1 / 4 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (4 * (J : ℝ))) ≤
              g T_cyc (margμ i) := by
          intro i
          by_cases hww' : w i = w' i
          · simp only [hww', ↓reduceIte]
            have hμi_nn : ∀ x : Fin N, 0 ≤ margμ i x := fun x =>
              Finset.sum_nonneg (fun z _ => by split_ifs <;> [exact hμ.1 z; exact le_rfl])
            exact g_nonneg T_cyc hμi_nn
          · simp only [hww', ↓reduceIte]
            let q : Fin (N * N) := finProdFinEquiv (w i, w' i)
            have hq_pair : sparsePairOfQ h J (by omega) q = (w i, w' i) :=
              sparsePairOfQ_of_ne h J (by omega) hww'
            let μ_i : Fin N → ℝ := margμ i
            have hm_ge1 : (1 / 2 : ℝ) ≤ μ_i (w i) := by
              have hterm_nn : ∀ z : Word N b.1,
                  0 ≤ @ite ℝ (z i = w i) (instDecidableEqFin N (z i) (w i)) (μ z) 0 := fun z =>
                by split_ifs <;> [exact hμ.1 z; exact le_rfl]
              have hterm_le : μ w ≤ μ_i (w i) := by
                dsimp [μ_i, margμ]
                calc
                  μ w = @ite ℝ (w i = w i) (instDecidableEqFin N (w i) (w i)) (μ w) 0 := by
                        simp only [↓reduceIte]
                  _ ≤ ∑ z : Word N b.1,
                        @ite ℝ (z i = w i) (instDecidableEqFin N (z i) (w i)) (μ z) 0 :=
                      Finset.single_le_sum (fun z _ => hterm_nn z) (Finset.mem_univ w)
              have hmw : (1 / 2 : ℝ) ≤ μ w := by
                dsimp [μ]
                split_ifs with h1 h2 <;> first | exact absurd rfl h1 | (norm_num; done)
              linarith
            have hm_ge2 : (1 / 2 : ℝ) ≤ μ_i (w' i) := by
              have hterm_nn : ∀ z : Word N b.1,
                  0 ≤ @ite ℝ (z i = w' i) (instDecidableEqFin N (z i) (w' i)) (μ z) 0 := fun z =>
                by split_ifs <;> [exact hμ.1 z; exact le_rfl]
              have hterm_le : μ w' ≤ μ_i (w' i) := by
                dsimp [μ_i, margμ]
                calc
                  μ w' = @ite ℝ (w' i = w' i) (instDecidableEqFin N (w' i) (w' i)) (μ w') 0 := by
                        simp only [↓reduceIte]
                  _ ≤ ∑ z : Word N b.1,
                        @ite ℝ (z i = w' i) (instDecidableEqFin N (z i) (w' i)) (μ z) 0 :=
                      Finset.single_le_sum (fun z _ => hterm_nn z) (Finset.mem_univ w')
              have hmw' : (1 / 2 : ℝ) ≤ μ w' := by
                dsimp [μ]
                have h0 : (0 : ℝ) ≤ 1 / 2 * (if w' = w then (1 : ℝ) else 0) := by
                  split_ifs <;> norm_num
                have h1 : (if w' = w' then (1 : ℝ) else 0) = 1 := by
                  by_cases h : w' = w'
                  · simp only [h, ↓reduceIte]
                  · exact absurd rfl h
                rw [h1]
                linarith
              linarith
            have hdist_eq : (sparseCycDist h J W₀ (w i) (w' i) : ℝ) =
                (1 / 2 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (2 * (J : ℝ)) := by
              dsimp [sparseCycDist]
              simp only [hww', ↓reduceIte]
              have hproj_w :
                  (⟨(w i).1 % 2 ^ h, Nat.mod_lt _ (pow_pos (by decide) h)⟩ : Fin M) = u i :=
                hwu i
              have hproj_w' :
                  (⟨(w' i).1 % 2 ^ h, Nat.mod_lt _ (pow_pos (by decide) h)⟩ : Fin M) = v i :=
                hw'v i
              rw [hproj_w, hproj_w']
              push_cast; rfl
            have hdist_nn : (0 : ℝ) ≤ (sparseCycDist h J W₀ (w i) (w' i) : ℝ) := by
              have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
              have hWb : -(B_int : ℝ) ≤ (W₀ (cycSub hM (u i) (v i)) : ℝ) := by
                exact_mod_cast (abs_le.mp (hW_bound (cycSub hM (u i) (v i)))).1
              have h5 : 5 * (B_int : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ5B
              have hBJ : (B_int : ℝ) / (2 * (J : ℝ)) ≤ 1 / 10 := by
                rw [div_le_div_iff₀ (mul_pos two_pos hJ_posR) (by positivity)]
                linarith
              have hdiv : -(1 / 10 : ℝ) ≤ (W₀ (cycSub hM (u i) (v i)) : ℝ) / (2 * (J : ℝ)) := by
                have hdiv_le := div_le_div_of_nonneg_right hWb (mul_pos two_pos hJ_posR).le
                rw [neg_div] at hdiv_le
                linarith [hBJ]
              rw [hdist_eq]
              linarith
            have hhq_ge : (1 / 4 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (4 * (J : ℝ)) ≤
                h_q T_cyc μ_i q := by
              refine Finset.le_inf' (fin_univ_nonempty T_cyc.hA) _ (fun a _ => ?_)
              have ha_lt : a.1 < 2 := a.2
              have ha_case : a.1 = 0 ∨ a.1 = 1 := by omega
              rcases ha_case with ha0 | ha1
              · have hsum_a : ∑ x : Fin N, μ_i x * (T_cyc.c x q a : ℝ) =
                    μ_i (w i) * (sparseCycDist h J W₀ (w i) (w' i) : ℝ) := by
                  have hterm : ∀ x : Fin N,
                      μ_i x * (T_cyc.c x q a : ℝ) =
                        if x = w i then μ_i (w i) * (sparseCycDist h J W₀ (w i) (w' i) : ℝ)
                        else 0 := by
                    intro x
                    have hc_eq : T_cyc.c x q a =
                        if x = w i then sparseCycDist h J W₀ (w i) (w' i) else 0 := by
                      dsimp [T_cyc, sparseCyclicTable]
                      simp only [ha0, ↓reduceIte, hq_pair]
                    rw [hc_eq]
                    by_cases hx : x = w i
                    · subst hx; simp only [↓reduceIte]
                    · simp only [hx, ↓reduceIte, Rat.cast_zero, mul_zero]
                  simp_rw [hterm, Finset.sum_ite_eq']
                  simp only [Finset.mem_univ, ↓reduceIte]
                have h1 := mul_le_mul_of_nonneg_right hm_ge1 hdist_nn
                rw [hdist_eq] at h1
                rw [show (1 / 2 : ℝ) *
                    ((1 / 2 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (2 * (J : ℝ))) =
                    (1 / 4 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (4 * (J : ℝ)) by ring] at h1
                have hsum_a' : μ_i (w i) *
                    ((1 / 2 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (2 * (J : ℝ))) =
                    ∑ x : Fin T_cyc.X, μ_i x * (T_cyc.c x q a : ℝ) := by
                  rw [← hdist_eq]; exact hsum_a.symm
                exact le_trans h1 (le_of_eq hsum_a')
              · have hsum_a : ∑ x : Fin N, μ_i x * (T_cyc.c x q a : ℝ) =
                    μ_i (w' i) * (sparseCycDist h J W₀ (w i) (w' i) : ℝ) := by
                  have ha_ne : a.1 ≠ 0 := by omega
                  have hterm : ∀ x : Fin N,
                      μ_i x * (T_cyc.c x q a : ℝ) =
                        if x = w' i then μ_i (w' i) * (sparseCycDist h J W₀ (w i) (w' i) : ℝ)
                        else 0 := by
                    intro x
                    have hc_eq : T_cyc.c x q a =
                        if x = w' i then sparseCycDist h J W₀ (w i) (w' i) else 0 := by
                      dsimp [T_cyc, sparseCyclicTable]
                      simp only [ha_ne, ↓reduceIte, hq_pair]
                    rw [hc_eq]
                    by_cases hx : x = w' i
                    · subst hx; simp only [↓reduceIte]
                    · simp only [hx, ↓reduceIte, Rat.cast_zero, mul_zero]
                  simp_rw [hterm, Finset.sum_ite_eq']
                  simp only [Finset.mem_univ, ↓reduceIte]
                have h1 := mul_le_mul_of_nonneg_right hm_ge2 hdist_nn
                rw [hdist_eq] at h1
                rw [show (1 / 2 : ℝ) *
                    ((1 / 2 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (2 * (J : ℝ))) =
                    (1 / 4 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (4 * (J : ℝ)) by ring] at h1
                have hsum_a' : μ_i (w' i) *
                    ((1 / 2 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (2 * (J : ℝ))) =
                    ∑ x : Fin T_cyc.X, μ_i x * (T_cyc.c x q a : ℝ) := by
                  rw [← hdist_eq]; exact hsum_a.symm
                exact le_trans h1 (le_of_eq hsum_a')
            have hg_le : h_q T_cyc μ_i q ≤ g T_cyc μ_i :=
              Finset.le_sup' (fun q' => h_q T_cyc μ_i q') (Finset.mem_univ q)
            exact le_trans hhq_ge hg_le
        have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsum_le :
            ∑ i : Fin b.1, (if w i = w' i then (0 : ℝ) else
              (1 / 4 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (4 * (J : ℝ))) ≤
            (b.1 : ℝ) * ((1 / 4 : ℚ) : ℝ) :=
          le_trans (Finset.sum_le_sum (fun i _ => hcoord_g i)) hsum_g
        have hmul4J := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 4 * (J : ℝ))
        rw [Finset.mul_sum] at hmul4J
        have hterm_eq : ∀ i : Fin b.1,
            4 * (J : ℝ) * (if w i = w' i then (0 : ℝ) else
              (1 / 4 : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ) / (4 * (J : ℝ))) =
            ((J : ℝ) + (W₀ (cycSub hM (u i) (v i)) : ℝ)) -
              (if w i = w' i then (J : ℝ) else 0) := by
          intro i
          by_cases hww' : w i = w' i
          · have heq_uv : u i = v i := by rw [← hwu i, ← hw'v i, hww']
            rw [heq_uv, cycSub_self, show (⟨0, hM⟩ : Fin (2 ^ h)) = 0 from rfl, hW_zero]
            simp [hww']
          · simp only [hww', ↓reduceIte, sub_zero]
            field [hJ_posR.ne']
        simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul] at hmul4J
        have hR4 : 4 * (J : ℝ) * ((b.1 : ℝ) * ((1 / 4 : ℚ) : ℝ)) = (b.1 : ℝ) * (J : ℝ) := by
          push_cast; ring
        have hJ_sum : ∑ i : Fin b.1, (if w i = w' i then (J : ℝ) else 0) =
            (J : ℝ) * ∑ i : Fin b.1, (if w i = w' i then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by by_cases hww' : w i = w' i <;> simp [hww'])
        linarith
      -- Average `hpair_pt` over `w ∈ fiber u, w' ∈ fiber v`:
      let hu_unif := shannonEntropy_uniform_finset hu
      let hv_unif := shannonEntropy_uniform_finset hv
      let μ_u : Word N b.1 → ℝ := fun z => if z ∈ fiber u then ((fiber u).card : ℝ)⁻¹ else 0
      let μ_v : Word N b.1 → ℝ := fun z => if z ∈ fiber v then ((fiber v).card : ℝ)⁻¹ else 0
      let marg_u : Fin b.1 → Fin N → ℝ := fun i x => ∑ w : Word N b.1, if w i = x then μ_u w else 0
      let marg_v : Fin b.1 → Fin N → ℝ := fun i x => ∑ w : Word N b.1, if w i = x then μ_v w else 0
      have hmarg_u_dist : ∀ i, IsProbDist (marg_u i) := fun i => marginal_isProbDist hu_unif.1 i
      have hmarg_v_dist : ∀ i, IsProbDist (marg_v i) := fun i => marginal_isProbDist hv_unif.1 i
      have havg_ineq :
          ∑ i : Fin b.1, (W₀ (cycSub hM (u i) (v i)) : ℝ) ≤
            (J : ℝ) * ∑ i : Fin b.1, ∑ x : Fin N, marg_u i x * marg_v i x := by
        have hsum_w :
            ∑ w ∈ fiber u, ∑ w' ∈ fiber v,
              ∑ i : Fin b.1, (W₀ (cycSub hM (u i) (v i)) : ℝ) ≤
            ∑ w ∈ fiber u, ∑ w' ∈ fiber v,
              ((J : ℝ) * ∑ i : Fin b.1, (if w i = w' i then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun w' hw' => hpair_pt w hw w' hw'))
        have hlhs_eq :
            ((fiber u).card : ℝ)⁻¹ * ((fiber v).card : ℝ)⁻¹ *
              (∑ w ∈ fiber u, ∑ w' ∈ fiber v,
                ∑ i : Fin b.1, (W₀ (cycSub hM (u i) (v i)) : ℝ)) =
            ∑ i : Fin b.1, (W₀ (cycSub hM (u i) (v i)) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
          have hfu : (0 : ℝ) < ((fiber u).card : ℝ) := Nat.cast_pos.mpr hu.card_pos
          have hfv : (0 : ℝ) < ((fiber v).card : ℝ) := Nat.cast_pos.mpr hv.card_pos
          field_simp [hfu.ne', hfv.ne']
        have hrhs_eq :
            ((fiber u).card : ℝ)⁻¹ * ((fiber v).card : ℝ)⁻¹ *
              (∑ w ∈ fiber u, ∑ w' ∈ fiber v,
                ((J : ℝ) * ∑ i : Fin b.1, (if w i = w' i then (1 : ℝ) else 0))) =
            (J : ℝ) * ∑ i : Fin b.1, ∑ x : Fin N, marg_u i x * marg_v i x := by
          have hinner_eq : ∀ i : Fin b.1,
              ∑ x : Fin N, marg_u i x * marg_v i x =
                ((fiber u).card : ℝ)⁻¹ * ((fiber v).card : ℝ)⁻¹ *
                  ∑ w ∈ fiber u, ∑ w' ∈ fiber v, (if w i = w' i then (1 : ℝ) else 0) := by
            intro i
            dsimp [marg_u, marg_v, μ_u, μ_v]
            have hu_sum : ∀ x : Fin N,
                (∑ w : Word N b.1, if w i = x then
                  (if w ∈ fiber u then ((fiber u).card : ℝ)⁻¹ else 0) else 0) =
                ((fiber u).card : ℝ)⁻¹ * ∑ w ∈ fiber u, (if w i = x then (1 : ℝ) else 0) := by
              intro x
              rw [Finset.mul_sum]
              have hf : Finset.univ.filter (fun w => w ∈ fiber u) = fiber u := by ext w; simp
              have h1 : ∀ w : Word N b.1,
                  (if w i = x then (if w ∈ fiber u then ((fiber u).card : ℝ)⁻¹ else 0) else 0) =
                  (if w ∈ fiber u then ((fiber u).card : ℝ)⁻¹ *
                    (if w i = x then (1 : ℝ) else 0) else 0) := by
                intro w
                by_cases hw1 : w i = x <;> by_cases hw2 : w ∈ fiber u <;> simp [hw1, hw2]
              simp_rw [h1, ← Finset.sum_filter, hf]
            have hv_sum : ∀ x : Fin N,
                (∑ w' : Word N b.1, if w' i = x then
                  (if w' ∈ fiber v then ((fiber v).card : ℝ)⁻¹ else 0) else 0) =
                ((fiber v).card : ℝ)⁻¹ * ∑ w' ∈ fiber v, (if w' i = x then (1 : ℝ) else 0) := by
              intro x
              rw [Finset.mul_sum]
              have hf : Finset.univ.filter (fun w' => w' ∈ fiber v) = fiber v := by ext w'; simp
              have h1 : ∀ w' : Word N b.1,
                  (if w' i = x then (if w' ∈ fiber v then ((fiber v).card : ℝ)⁻¹ else 0) else 0) =
                  (if w' ∈ fiber v then ((fiber v).card : ℝ)⁻¹ *
                    (if w' i = x then (1 : ℝ) else 0) else 0) := by
                intro w'
                by_cases hw1 : w' i = x <;> by_cases hw2 : w' ∈ fiber v <;> simp [hw1, hw2]
              simp_rw [h1, ← Finset.sum_filter, hf]
            simp_rw [hu_sum, hv_sum]
            calc
              ∑ x : Fin N,
                  (((fiber u).card : ℝ)⁻¹ * ∑ w ∈ fiber u, if w i = x then (1 : ℝ) else 0) *
                  (((fiber v).card : ℝ)⁻¹ * ∑ w' ∈ fiber v, if w' i = x then (1 : ℝ) else 0)
                  = ((fiber u).card : ℝ)⁻¹ * ((fiber v).card : ℝ)⁻¹ *
                    ∑ x : Fin N, (∑ w ∈ fiber u, if w i = x then (1 : ℝ) else 0) *
                      (∑ w' ∈ fiber v, if w' i = x then (1 : ℝ) else 0) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl (fun x _ => by ring)
              _ = ((fiber u).card : ℝ)⁻¹ * ((fiber v).card : ℝ)⁻¹ *
                    ∑ w ∈ fiber u, ∑ w' ∈ fiber v, (if w i = w' i then (1 : ℝ) else 0) := by
                    congr 1
                    have hexp : ∀ x : Fin N,
                        (∑ w ∈ fiber u, if w i = x then (1 : ℝ) else 0) *
                          (∑ w' ∈ fiber v, if w' i = x then (1 : ℝ) else 0) =
                        ∑ w ∈ fiber u, ∑ w' ∈ fiber v,
                          if w i = x ∧ w' i = x then (1 : ℝ) else 0 := by
                      intro x
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl (fun w _ => ?_)
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl (fun w' _ => by
                        by_cases h1 : w i = x <;> by_cases h2 : w' i = x <;> simp [h1, h2])
                    simp_rw [hexp]
                    rw [Finset.sum_comm]
                    have hsw : ∀ w ∈ fiber u,
                        ∑ x : Fin N, ∑ w' ∈ fiber v,
                          (if w i = x ∧ w' i = x then (1 : ℝ) else 0) =
                        ∑ w' ∈ fiber v, (if w i = w' i then (1 : ℝ) else 0) := by
                      intro w _
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl (fun w' _ => ?_)
                      rw [Finset.sum_eq_single (w i)]
                      · by_cases hww' : w i = w' i <;> simp [hww', eq_comm]
                      · intro x _ hx; simp [hx.symm]
                      · intro hm; exact False.elim (hm (Finset.mem_univ _))
                    exact Finset.sum_congr rfl hsw
          simp_rw [hinner_eq, ← Finset.mul_sum]
          have hsw2 : ∑ w ∈ fiber u, ∑ i : Fin b.1, ∑ w' ∈ fiber v,
                (if w i = w' i then (1 : ℝ) else 0) =
              ∑ w ∈ fiber u, ∑ w' ∈ fiber v, ∑ i : Fin b.1,
                (if w i = w' i then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
          have hcomm :
              (∑ w ∈ fiber u, ∑ i : Fin b.1, ∑ w' ∈ fiber v,
                (if w i = w' i then (1 : ℝ) else 0)) =
              ∑ i : Fin b.1, ∑ w ∈ fiber u, ∑ w' ∈ fiber v,
                (if w i = w' i then (1 : ℝ) else 0) := Finset.sum_comm
          conv_lhs => rw [← hsw2, hcomm]
          ring
        have hmul_pos : 0 ≤ ((fiber u).card : ℝ)⁻¹ * ((fiber v).card : ℝ)⁻¹ := by positivity
        have hdiv := mul_le_mul_of_nonneg_left hsum_w hmul_pos
        linarith
      -- Bound `∑ x, marg_u i x * marg_v i x ≤ (max_u + max_v) / 2` and use `H ≤ 1 + (1 - max) J`:
      let maxU : Fin b.1 → ℝ := fun i => Finset.univ.sup' (fin_univ_nonempty hN) (marg_u i)
      let maxV : Fin b.1 → ℝ := fun i => Finset.univ.sup' (fin_univ_nonempty hN) (marg_v i)
      have hdot_le : ∀ i : Fin b.1,
          ∑ x : Fin N, marg_u i x * marg_v i x ≤ (maxU i + maxV i) / 2 := by
        intro i
        have h1 : ∑ x : Fin N, marg_u i x * marg_v i x ≤ maxU i := by
          calc
            ∑ x : Fin N, marg_u i x * marg_v i x
                ≤ ∑ x : Fin N, maxU i * marg_v i x :=
                  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right
                    (Finset.le_sup' (marg_u i) (Finset.mem_univ x)) ((hmarg_v_dist i).1 x))
            _ = maxU i := by rw [← Finset.mul_sum, (hmarg_v_dist i).2, mul_one]
        have h2 : ∑ x : Fin N, marg_u i x * marg_v i x ≤ maxV i := by
          calc
            ∑ x : Fin N, marg_u i x * marg_v i x
                ≤ ∑ x : Fin N, marg_u i x * maxV i :=
                  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
                    (Finset.le_sup' (marg_v i) (Finset.mem_univ x)) ((hmarg_u_dist i).1 x))
            _ = maxV i := by rw [← Finset.sum_mul, (hmarg_u_dist i).2, one_mul]
        linarith
      have hmax_J_bound : ∀ (w_u : Word M b.1) (hu_ne : (fiber w_u).Nonempty),
          let μ0 : Word N b.1 → ℝ := fun z => if z ∈ fiber w_u then ((fiber w_u).card : ℝ)⁻¹ else 0
          let m0 : Fin b.1 → Fin N → ℝ := fun i x => ∑ w : Word N b.1, if w i = x then μ0 w else 0
          let mx0 : Fin b.1 → ℝ := fun i => Finset.univ.sup' (fin_univ_nonempty hN) (m0 i)
          (J : ℝ) * ∑ i : Fin b.1, mx0 i ≤ deficit w_u + (b.1 : ℝ) := by
        intro w_u hu_ne μ0 m0 mx0
        have hunif := shannonEntropy_uniform_finset hu_ne
        have hsubadd := shannonEntropy_word_le_sum hunif.1
        have hcoord_ent : ∀ i : Fin b.1,
            shannonEntropy (m0 i) ≤ 1 + (1 - mx0 i) * (J : ℝ) := by
          intro i
          let S_i := { x : Fin N // proj x = w_u i }
          have hS_i_card : Fintype.card S_i = 2 ^ J := by
            let e : Fin (2 ^ J) ≃ S_i :=
              { toFun := fun t => ⟨⟨t.1 * M + (w_u i).1, by
                  have ht := t.2
                  have hu := (w_u i).2
                  have hNM : N = M * 2 ^ J := by dsimp [N, M]; rw [pow_add]
                  have h1 : t.1 * M + (w_u i).1 < (t.1 + 1) * M := by
                    rw [Nat.add_mul, Nat.one_mul]
                    exact Nat.add_lt_add_left hu (t.1 * M)
                  have h2 : (t.1 + 1) * M ≤ (2 ^ J) * M := Nat.mul_le_mul_right M ht
                  rw [hNM, mul_comm M (2 ^ J)]
                  exact lt_of_lt_of_le h1 h2⟩, by
                    ext
                    dsimp [proj]
                    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (w_u i).2]⟩
                invFun := fun z => ⟨z.1.1 / M, by
                  have hNM : N = M * 2 ^ J := by dsimp [N, M]; rw [pow_add]
                  have hz' : z.1.1 < M * 2 ^ J := by rw [← hNM]; exact z.1.2
                  exact Nat.div_lt_of_lt_mul hz'⟩
                left_inv := fun t => by
                  ext
                  have hu := (w_u i).2
                  dsimp only
                  rw [Nat.mul_comm t.1 M, Nat.mul_add_div hM, Nat.div_eq_of_lt hu, add_zero]
                right_inv := fun z => by
                  ext
                  have hp : (z.1.1 % M) = (w_u i).1 := congrArg Fin.val z.2
                  have hd := Nat.div_add_mod z.1.1 M
                  dsimp only
                  rw [Nat.mul_comm (z.1.1 / M) M, ← hp, hd] }
            rw [← Fintype.card_congr e, Fintype.card_fin]
          have hS_i_ne : Nonempty S_i := by
            have h0 : 0 < Fintype.card S_i := by rw [hS_i_card]; exact pow_pos (by decide) J
            exact Fintype.card_pos_iff.mp h0
          let m_sub : S_i → ℝ := fun x => m0 i x.1
          have hm_supp : ∀ x : Fin N, proj x ≠ w_u i → m0 i x = 0 := by
            intro x hx
            dsimp [m0, μ0]
            refine Finset.sum_eq_zero (fun w _ => ?_)
            by_cases hw : w i = x
            · subst hw
              have hnot : w ∉ fiber w_u := fun hm =>
                hx (congrFun (Finset.mem_filter.mp hm).2 i)
              simp [hnot]
            · simp [hw]
          have hm_sub_dist : IsProbDist m_sub := by
            refine ⟨fun x => (marginal_isProbDist hunif.1 i).1 x.1, ?_⟩
            have hsum_eq : ∑ x : S_i, m0 i x.1 = ∑ x : Fin N, m0 i x := by
              have hsub : ∑ x : S_i, m0 i x.1 =
                  ∑ x ∈ Finset.univ.filter (fun y : Fin N => proj y = w_u i), m0 i x := by
                exact (Finset.sum_subtype (Finset.univ.filter (fun y : Fin N => proj y = w_u i))
                  (p := fun y => proj y = w_u i) (fun y => by simp) (fun x => m0 i x)).symm
              rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun y : Fin N => proj y = w_u i) (m0 i)]
              have hzero : ∑ x ∈ Finset.univ.filter (fun y : Fin N => proj y ≠ w_u i), m0 i x = 0 :=
                Finset.sum_eq_zero (fun x hx => hm_supp x (Finset.mem_filter.mp hx).2)
              have hf : Finset.univ.filter (fun y : Fin N => ¬ proj y = w_u i) =
                  Finset.univ.filter (fun y : Fin N => proj y ≠ w_u i) := rfl
              rw [hf, hzero, add_zero]
            rw [hsum_eq]
            exact (marginal_isProbDist hunif.1 i).2
          have hent_eq : shannonEntropy m_sub = shannonEntropy (m0 i) := by
            unfold shannonEntropy
            congr 1
            have hsub : ∑ x : S_i, (if m_sub x = 0 then (0 : ℝ) else m_sub x * log2 (m_sub x)) =
                ∑ x ∈ Finset.univ.filter (fun y : Fin N => proj y = w_u i),
                  (if m0 i x = 0 then 0 else m0 i x * log2 (m0 i x)) := by
              exact (Finset.sum_subtype (Finset.univ.filter (fun y : Fin N => proj y = w_u i))
                (p := fun y => proj y = w_u i) (fun y => by simp)
                (fun x => if m0 i x = 0 then 0 else m0 i x * log2 (m0 i x))).symm
            rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun y : Fin N => proj y = w_u i)
              (fun x => if m0 i x = 0 then 0 else m0 i x * log2 (m0 i x))]
            have hzero : ∑ x ∈ Finset.univ.filter (fun y : Fin N => proj y ≠ w_u i),
                (if m0 i x = 0 then (0 : ℝ) else m0 i x * log2 (m0 i x)) = 0 :=
              Finset.sum_eq_zero (fun x hx => by simp [hm_supp x (Finset.mem_filter.mp hx).2])
            have hf : Finset.univ.filter (fun y : Fin N => ¬ proj y = w_u i) =
                Finset.univ.filter (fun y : Fin N => proj y ≠ w_u i) := rfl
            rw [hf, hzero, add_zero]
          obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hN) (m0 i)
          have hx0_in : proj x0 = w_u i := by
            by_contra hne
            have hm0_zero : m0 i x0 = 0 := hm_supp x0 hne
            have hall0 : ∀ y : Fin N, m0 i y ≤ 0 := fun y => by
              have := Finset.le_sup' (m0 i) (Finset.mem_univ y)
              linarith
            have hsum0 : ∑ y : Fin N, m0 i y ≤ 0 := Finset.sum_nonpos (fun y _ => hall0 y)
            linarith [(marginal_isProbDist hunif.1 i).2]
          let x0_sub : S_i := ⟨x0, hx0_in⟩
          have hsub_ent := shannonEntropy_le_one_add_one_sub_max hm_sub_dist x0_sub
          rw [hent_eq, hS_i_card] at hsub_ent
          have hlogJ : log2 ((2 ^ J : ℕ) : ℝ) = (J : ℝ) := by
            have hcast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; rfl
            rw [hcast, log2_pow_eq (by norm_num) J, log2_two, mul_one]
          rw [hlogJ] at hsub_ent
          have hmx_eq : m_sub x0_sub = mx0 i := hx0.symm
          rwa [hmx_eq] at hsub_ent
        have hsum_ent : log2 ((fiber w_u).card : ℝ) ≤
            ∑ i : Fin b.1, (1 + (1 - mx0 i) * (J : ℝ)) := by
          have := le_trans (hunif.2.symm.le) (le_trans hsubadd
            (Finset.sum_le_sum (fun i _ => hcoord_ent i)))
          exact this
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          at hsum_ent
        have hsum_mul : ∑ i : Fin b.1, (1 - mx0 i) * (J : ℝ) =
            (b.1 : ℝ) * (J : ℝ) - (J : ℝ) * ∑ i : Fin b.1, mx0 i := by
          have h1 : ∀ i : Fin b.1, (1 - mx0 i) * (J : ℝ) = (J : ℝ) - (J : ℝ) * mx0 i :=
            fun i => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
        dsimp [deficit]
        linarith
      have hU := hmax_J_bound u hu
      have hV := hmax_J_bound v hv
      have hdot_sum :
          (J : ℝ) * ∑ i : Fin b.1, ∑ x : Fin N, marg_u i x * marg_v i x ≤
            ((J : ℝ) * ∑ i : Fin b.1, maxU i + (J : ℝ) * ∑ i : Fin b.1, maxV i) / 2 := by
        have h1 : ∑ i : Fin b.1, ∑ x : Fin N, marg_u i x * marg_v i x ≤
            (∑ i : Fin b.1, maxU i + ∑ i : Fin b.1, maxV i) / 2 := by
          calc
            ∑ i : Fin b.1, ∑ x : Fin N, marg_u i x * marg_v i x
                ≤ ∑ i : Fin b.1, (maxU i + maxV i) / 2 :=
                  Finset.sum_le_sum (fun i _ => hdot_le i)
            _ = (∑ i : Fin b.1, (maxU i + maxV i)) / 2 := by
                  simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
            _ = (∑ i : Fin b.1, maxU i + ∑ i : Fin b.1, maxV i) / 2 := by
                  rw [Finset.sum_add_distrib]
        have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        have hmul := mul_le_mul_of_nonneg_left h1 hJ_nn
        linarith
      linarith
    -- Bucket decomposition over `k ∈ Fin (J + 1)`:
    let bucket : Word M b.1 → ℕ := fun u => Nat.floor (deficit u / (b.1 : ℝ))
    have hdef_bounds : ∀ u : Word M b.1, (fiber u).Nonempty →
        0 ≤ deficit u ∧ deficit u ≤ (b.1 : ℝ) * (J : ℝ) := by
      intro u hu
      have hc_pos : (0 : ℝ) < ((fiber u).card : ℝ) := Nat.cast_pos.mpr hu.card_pos
      have hc_ge1 : (1 : ℝ) ≤ ((fiber u).card : ℝ) := by exact_mod_cast hu.card_pos
      have hc_le : ((fiber u).card : ℝ) ≤ (2 : ℝ) ^ (b.1 * J) := by
        have h1 := hfiber_card_le u
        have h2 : (2 ^ J) ^ b.1 = 2 ^ (b.1 * J) := by rw [← pow_mul, mul_comm]
        rw [h2] at h1
        exact_mod_cast h1
      have hlog_nn : 0 ≤ log2 ((fiber u).card : ℝ) := log2_nonneg hc_ge1
      have hlog_le : log2 ((fiber u).card : ℝ) ≤ (b.1 : ℝ) * (J : ℝ) := by
        have h1 := log2_le_log2 hc_pos hc_le
        rwa [log2_pow_eq (by norm_num) (b.1 * J), log2_two, mul_one, Nat.cast_mul] at h1
      dsimp [deficit]
      exact ⟨by linarith, by linarith⟩
    have hbucket_le : ∀ u : Word M b.1, (fiber u).Nonempty → bucket u ≤ J := by
      intro u hu
      have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
      have hdiv_le : deficit u / (b.1 : ℝ) ≤ (J : ℝ) := by
        rw [div_le_iff₀ hb_pos, mul_comm]
        exact (hdef_bounds u hu).2
      exact Nat.floor_le_of_le hdiv_le
    let Uk : ℕ → Finset (Word M b.1) := fun k =>
      Finset.univ.filter (fun u => (fiber u).Nonempty ∧ bucket u = k)
    have hbucket_sum_le : ∀ k : ℕ, k ≤ J →
        ∑ u ∈ Uk k, ((fiber u).card : ℝ) ≤
          (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2)) := by
      intro k hk
      by_cases hUk : (Uk k).Nonempty
      · have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
        have hpsi_le : cycPsi hM W₀ (Uk k) ≤ ((k : ℝ) + 2) * (b.1 : ℝ) := by
          refine cycPsi_le_of_forall hM W₀ hUk (fun u1 hu1 u2 hu2 => ?_)
          have hfu1 := (Finset.mem_filter.mp hu1).2
          have hfu2 := (Finset.mem_filter.mp hu2).2
          have hd1 : deficit u1 < ((k : ℝ) + 1) * (b.1 : ℝ) := by
            have hlt : deficit u1 / (b.1 : ℝ) < (bucket u1 : ℝ) + 1 := Nat.lt_floor_add_one _
            rw [hfu1.2] at hlt
            exact (div_lt_iff₀ hb_pos).mp hlt
          have hd2 : deficit u2 < ((k : ℝ) + 1) * (b.1 : ℝ) := by
            have hlt : deficit u2 / (b.1 : ℝ) < (bucket u2 : ℝ) + 1 := Nat.lt_floor_add_one _
            rw [hfu2.2] at hlt
            exact (div_lt_iff₀ hb_pos).mp hlt
          have hpd := hpair_deficit u1 u2 hfu1.1 hfu2.1
          linarith
        have hUk_card_le : ((Uk k).card : ℝ) ≤
            (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (k : ℝ) + 2)) := by
          have hmem : (log2 ((Uk k).card : ℝ) - cycPsi hM W₀ (Uk k)) / (b.1 : ℝ) ≤ cycPW h W₀ :=
            le_csSup (cycPW_bddAbove W₀ hW_zero) ⟨b, Uk k, hUk, rfl⟩
          have hlog_le : log2 ((Uk k).card : ℝ) ≤ (b.1 : ℝ) * (cycPW h W₀ + (k : ℝ) + 2) := by
            have h1 := (div_le_iff₀ hb_pos).mp hmem
            nlinarith
          have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
          have hUk_pos : (0 : ℝ) < ((Uk k).card : ℝ) := Nat.cast_pos.mpr hUk.card_pos
          have h2eq : (2 : ℝ) ^ log2 ((Uk k).card : ℝ) = ((Uk k).card : ℝ) := by
            unfold log2
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              mul_div_cancel₀ _ log_two_pos.ne']
            exact Real.exp_log hUk_pos
          rwa [h2eq] at hpow
        have hfib_le : ∀ u ∈ Uk k,
            ((fiber u).card : ℝ) ≤ (2 : ℝ) ^ ((b.1 : ℝ) * ((J : ℝ) - (k : ℝ))) := by
          intro u hu
          have hu_spec := (Finset.mem_filter.mp hu).2
          have hk_le : (k : ℝ) ≤ deficit u / (b.1 : ℝ) := by
            rw [← hu_spec.2]
            exact Nat.floor_le (div_nonneg (hdef_bounds u hu_spec.1).1 hb_pos.le)
          have hd_ge : (k : ℝ) * (b.1 : ℝ) ≤ deficit u := (le_div_iff₀ hb_pos).mp hk_le
          have hlog_le : log2 ((fiber u).card : ℝ) ≤ (b.1 : ℝ) * ((J : ℝ) - (k : ℝ)) := by
            dsimp [deficit] at hd_ge
            linarith
          have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
          have hfu_pos : (0 : ℝ) < ((fiber u).card : ℝ) := Nat.cast_pos.mpr hu_spec.1.card_pos
          have h2eq : (2 : ℝ) ^ log2 ((fiber u).card : ℝ) = ((fiber u).card : ℝ) := by
            unfold log2
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              mul_div_cancel₀ _ log_two_pos.ne']
            exact Real.exp_log hfu_pos
          rwa [h2eq] at hpow
        calc
          ∑ u ∈ Uk k, ((fiber u).card : ℝ)
              ≤ ∑ _u ∈ Uk k, (2 : ℝ) ^ ((b.1 : ℝ) * ((J : ℝ) - (k : ℝ))) :=
                Finset.sum_le_sum (fun u hu => hfib_le u hu)
          _ = ((Uk k).card : ℝ) * (2 : ℝ) ^ ((b.1 : ℝ) * ((J : ℝ) - (k : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (k : ℝ) + 2)) *
                (2 : ℝ) ^ ((b.1 : ℝ) * ((J : ℝ) - (k : ℝ))) :=
                mul_le_mul_of_nonneg_right hUk_card_le (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2)) := by
                rw [← Real.rpow_add (by norm_num)]
                congr 1; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hUk
        rw [hUk, Finset.sum_empty]
        exact Real.rpow_nonneg (by norm_num) _
    have hB_card_split : (B.card : ℝ) ≤
        ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2)) := by
      have hB_eq_part : B = Finset.univ.biUnion (fun u : Word M b.1 => fiber u) := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
        exact ⟨fun hz => ⟨projW z, hz, rfl⟩, fun ⟨_, hz, _⟩ => hz⟩
      have hB_sum : (B.card : ℝ) = ∑ u : Word M b.1, ((fiber u).card : ℝ) := by
        rw [hB_eq_part, Finset.card_biUnion]
        · push_cast; rfl
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have h1 := (Finset.mem_filter.mp hz1).2
          have h2 := (Finset.mem_filter.mp hz2).2
          exact hne (h1.symm.trans h2)
      have hsplit_k :
          ∑ u : Word M b.1, ((fiber u).card : ℝ) =
            ∑ k ∈ Finset.range (J + 1), ∑ u ∈ Uk k, ((fiber u).card : ℝ) := by
        have hdrop : ∑ u : Word M b.1, ((fiber u).card : ℝ) =
            ∑ u ∈ Finset.univ.filter (fun u : Word M b.1 => (fiber u).Nonempty),
              ((fiber u).card : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun u : Word M b.1 => (fiber u).Nonempty) (fun u => ((fiber u).card : ℝ))]
          have h0 : ∑ u ∈ Finset.univ.filter (fun u : Word M b.1 => ¬ (fiber u).Nonempty),
              ((fiber u).card : ℝ) = 0 := by
            refine Finset.sum_eq_zero (fun u hu => ?_)
            have hne := (Finset.mem_filter.mp hu).2
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            simp [hne]
          linarith
        rw [hdrop]
        have hU_part : Finset.univ.filter (fun u : Word M b.1 => (fiber u).Nonempty) =
            (Finset.range (J + 1)).biUnion Uk := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, Uk]
          constructor
          · intro hu
            exact ⟨bucket u, Nat.lt_succ_of_le (hbucket_le u hu), hu, rfl⟩
          · rintro ⟨_, _, hu, _⟩
            exact hu
        rw [hU_part, Finset.sum_biUnion]
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne (((Finset.mem_filter.mp hu1).2.2.symm).trans (Finset.mem_filter.mp hu2).2.2)
      rw [hB_sum, hsplit_k]
      calc
        ∑ k ∈ Finset.range (J + 1), ∑ u ∈ Uk k, ((fiber u).card : ℝ)
            ≤ ∑ _k ∈ Finset.range (J + 1),
                (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2)) :=
              Finset.sum_le_sum (fun k hk => hbucket_sum_le k (Nat.lt_succ_iff.mp
                (Finset.mem_range.mp hk)))
        _ = ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_le : (N ^ b.1 : ℝ) ≤
        (K : ℝ) * (((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2))) := by
      have h1 : (N ^ b.1 : ℝ) ≤ (K : ℝ) * (B.card : ℝ) := (div_le_iff₀' hK_pos).mp hk0
      exact le_trans h1 (mul_le_mul_of_nonneg_left hB_card_split hK_pos.le)
    have hN_posR : (0 : ℝ) < (N ^ b.1 : ℝ) := by positivity
    have hlog := log2_le_log2 hN_posR hN_le
    have hN_eq : (N ^ b.1 : ℝ) = (2 : ℝ) ^ ((b.1 : ℝ) * ((h : ℝ) + (J : ℝ))) := by
      have hcast : (N : ℝ) = (2 : ℝ) ^ (h + J) := by dsimp [N]; push_cast; rfl
      rw [hcast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hJ1_pos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [hN_eq, log2_two_rpow, log2_mul_add hK_pos (mul_pos hJ1_pos hpow_pos),
      log2_mul_add hJ1_pos hpow_pos, log2_two_rpow] at hlog
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hdiv := div_le_div_of_nonneg_right hlog hb_pos.le
    rw [mul_div_cancel_left₀ _ hb_pos.ne'] at hdiv
    have hsplit_r :
        (log2 (K : ℝ) + (log2 ((J + 1 : ℕ) : ℝ) +
          (b.1 : ℝ) * (cycPW h W₀ + (J : ℝ) + 2))) / (b.1 : ℝ) =
        log2 (K : ℝ) / (b.1 : ℝ) + log2 ((J + 1 : ℕ) : ℝ) / (b.1 : ℝ) +
          (cycPW h W₀ + (J : ℝ) + 2) := by
      field [hb_pos.ne']
    rw [hsplit_r] at hdiv
    linarith
  have hfek := (fekete_rate_tendsto T_cyc (1 / 4) (by norm_num)).1
  have hbound_eps : ∀ ε > 0, (h : ℝ) - cycPW h W₀ - 2 - ε ≤ R_J T_cyc (1 / 4) (by norm_num) := by
    intro ε hε
    have hlogJ_tend : Filter.Tendsto
        (fun n : ℕ => log2 ((J + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff_tend : Filter.Tendsto
        (fun n : ℕ => (if hn : 0 < n then
          log2 (K_J T_cyc ⟨n, hn⟩ (1 / 4) (by norm_num) : ℝ) / (n : ℝ) else 0) +
          log2 ((J + 1 : ℕ) : ℝ) / (n : ℝ))
        Filter.atTop (nhds (R_J T_cyc (1 / 4) (by norm_num) + 0)) := hfek.add hlogJ_tend
    rw [add_zero] at hdiff_tend
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hdiff_tend) ε hε
    let n : ℕ := max N0 1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hN0_le : N0 ≤ n := le_max_left _ _
    have h1 := hblock_bound ⟨n, hn_pos⟩
    have h2 := hN0 n hN0_le
    rw [Real.dist_eq] at h2
    have hlt := (abs_lt.mp h2).2
    rw [dite_eq_left_of_eq_true (eq_true hn_pos)] at hlt
    linarith
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  linarith [hbound_eps ε hε]

/-- Unbounded-band side of §12 at `D = 1/4`: when `sup_t t * η(t) = ∞`, cyclic embedding into
    `2^(h + J)` (`J ≥ 5B`, `2 * J * η(t) > B`) yields a valid §12 metric satisfying `(12.3)`. -/
theorem sparse_cyclic_unbounded_band_12 (η : ℕ → ℚ)
    (hη_valid : ∀ t : ℕ, 1 ≤ t → 0 < η t ∧ η t ≤ 1 / 8)
    (hunbounded : ∀ C : ℚ, ∃ t : ℕ, 1 ≤ t ∧ C < (t : ℚ) * η t)
    (h : ℕ) (hh : 1 ≤ h)
    (W₀ : Fin (2 ^ h) → ℤ) (B_int : ℕ) (hB : 1 ≤ B_int)
    (hW_zero : W₀ 0 = 0)
    (hW_symm : ∀ d : Fin (2 ^ h), W₀ (cycNeg (pow_pos (by decide) h) d) = W₀ d)
    (hW_bound : ∀ d : Fin (2 ^ h), |W₀ d| ≤ (B_int : ℤ)) :
    ∃ (t : ℕ) (ht : h + 5 * B_int ≤ t),
      let J := t - h
      have hJ : 1 ≤ J := by omega
      have hJ5B : 5 * B_int ≤ J := by omega
      5 * B_int ≤ J ∧
      (B_int : ℚ) < 2 * (J : ℚ) * η t ∧
      IsSparseCyclicMetric12 t (η t) (sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound) ∧
      ((h : ℝ) - cycPW h W₀ - 2 ≤
        R_J (sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound) (1 / 4) (by norm_num) ∧
       R_J (sparseCyclicTable h J hh hJ W₀ B_int hJ5B hW_bound) (1 / 4) (by norm_num) ≤
        (h : ℝ) - cycAW h W₀) := by
  obtain ⟨t, ht1, ht_big⟩ := hunbounded ((B_int : ℚ) + (h : ℚ))
  have hη_b := hη_valid t ht1
  have ht_ge : h + 5 * B_int ≤ t := by
    have h1 : (t : ℚ) * (1 / 8 : ℚ) ≥ (t : ℚ) * η t :=
      mul_le_mul_of_nonneg_left hη_b.2 (Nat.cast_nonneg t)
    have h2 : (B_int : ℚ) + (h : ℚ) < (t : ℚ) / 8 := by linarith [ht_big]
    have h3 : 8 * (B_int : ℚ) + 8 * (h : ℚ) < (t : ℚ) := by linarith
    have h4 : 8 * B_int + 8 * h < t := by exact_mod_cast h3
    omega
  let J : ℕ := t - h
  have hJ : 1 ≤ J := by omega
  have hJ5B : 5 * B_int ≤ J := by omega
  have hJ_eta : (B_int : ℚ) < 2 * (J : ℚ) * η t := by
    have hJ_cast : (J : ℚ) = (t : ℚ) - (h : ℚ) := by
      dsimp [J]; rw [Nat.cast_sub (by omega)]
    have h2h : 2 * (h : ℚ) * η t ≤ (h : ℚ) / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hη_b.2 (by positivity : 0 ≤ 2 * (h : ℚ))
      linarith
    rw [hJ_cast]
    nlinarith [hη_b.1, hη_b.2, (by exact_mod_cast hB : (1 : ℚ) ≤ (B_int : ℚ))]
  have hmet := sparseCyclicTable_isMetric12 h J hh hJ W₀ B_int hB hJ5B hW_symm hW_bound
    (η t) hη_b.1 hη_b.2 hJ_eta
  have ht_eq : h + J = t := by dsimp [J]; omega
  rw [ht_eq] at hmet
  have hlo := sparse_cyclic_lower_12_3 h J hh hJ W₀ B_int hB hJ5B hW_zero hW_symm hW_bound
  have hhi := sparse_cyclic_upper_12_3 h J hh hJ W₀ B_int hB hJ5B hW_zero hW_symm hW_bound
  exact ⟨t, ht_ge, hJ5B, hJ_eta, hmet, hlo, hhi⟩

/-- Bounded-band side of §21.2 at arbitrary interior `0 < D < 1`:
    when `t * η(t) ≤ B`, time-sharing fraction `η(t) / (2D + η(t))` yields
    `R_J(T, D) ≤ t * η(t) / (2D + η(t)) ≤ B / (2D) ≤ B / (2D) + 1`. -/
theorem metr_prescribed_band_bounded_21_2 (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1)
    (η : ℕ → ℚ) (B : ℚ)
    (hband : ∀ t : ℕ, 1 ≤ t →
      0 < η t ∧ η t ≤ min D (1 - D) / 2 ∧ (t : ℚ) * η t ≤ B)
    (t : ℕ) (ht : 1 ≤ t) (T : MetricLossTable) (hTX : T.X = 2 ^ t)
    (hT : InMetricClassLH (D - η t / 2) (D + η t / 2) T) :
    R_J T.toLossTable D hD0.le ≤
      (t : ℝ) * (η t : ℝ) / (2 * (D : ℝ) + (η t : ℝ)) ∧
    R_J T.toLossTable D hD0.le ≤ (B : ℝ) / (2 * (D : ℝ)) ∧
    R_J T.toLossTable D hD0.le ≤ (B : ℝ) / (2 * (D : ℝ)) + 1 := by
  classical
  have _ := hD1
  have hη_spec := hband t ht
  have hη_pos : 0 < η t := hη_spec.1
  have hB_le : (t : ℚ) * η t ≤ B := hη_spec.2.2
  let H_t : ℚ := D + η t / 2
  have hHt_pos : 0 ≤ H_t := by dsimp [H_t]; linarith
  have hR0 : R_J T.toLossTable 0 (le_refl 0) ≤ (t : ℝ) := by
    have hord := rate_ordering_and_fekete T.toLossTable 0 (le_refl 0) (by norm_num)
    have hlog : log2 (T.X : ℝ) = (t : ℝ) := by
      rw [hTX]
      have hcast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by push_cast; rfl
      rw [hcast, log2_pow_eq (by norm_num) t, log2_two, mul_one]
    linarith [hord.2.1, hord.2.2.1, hord.2.2.2]
  have hRH : R_J T.toLossTable H_t hHt_pos = 0 := by
    have hKJ1 : K_J T.toLossTable 1 H_t hHt_pos = 1 := by
      refine le_antisymm ?_ (K_J_ge_one T.toLossTable 1 H_t hHt_pos)
      let a0 : Fin T.A := ⟨0, T.hA⟩
      have hfeas : HasJCoverSize T.toLossTable 1 H_t 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ?_⟩
        refine ⟨fun _ _ => diracSimplex T.hA a0, fun u _ q => ?_⟩
        dsimp only
        change ∑ i : Fin 1, ∑ a : Fin T.A,
            (diracSimplex T.hA a0).probs a * (T.c (u i) (q i) a : ℝ) ≤
            (((1 : ℕ+) : ℕ) : ℝ) * (H_t : ℝ)
        rw [Fin.sum_univ_one]
        have hsum_a : ∑ a : Fin T.A, (diracSimplex T.hA a0).probs a * (T.c (u 0) (q 0) a : ℝ) =
            (T.c (u 0) (q 0) a0 : ℝ) := by simp [diracSimplex]
        rw [hsum_a]
        let y0 : Fin T.X := ⟨a0.1, Nat.lt_of_lt_of_eq a0.2 T.eq_dim⟩
        have hle_H : (T.c (u 0) (q 0) a0 : ℝ) ≤ (H_t : ℝ) := by
          by_cases hxy : (u 0).1 = y0.1
          · have ha_eq : a0 = ⟨(u 0).1, Nat.lt_of_lt_of_eq (u 0).2 T.eq_dim.symm⟩ :=
              Fin.ext hxy.symm
            rw [ha_eq, T.diag_zero, Rat.cast_zero]
            exact Rat.cast_nonneg.mpr hHt_pos
          · have ha_eq : a0 = ⟨y0.1, Nat.lt_of_lt_of_eq y0.2 T.eq_dim.symm⟩ := Fin.ext rfl
            rw [ha_eq]
            rcases hT.2.2.2 (u 0) y0 (q 0) hxy with hl | hh
            · rw [hl]
              exact_mod_cast (by dsimp [H_t]; linarith [hη_pos] : D - η t / 2 ≤ H_t)
            · rw [hh]
        rw [show (((1 : ℕ+) : ℕ) : ℝ) = 1 from by
          exact_mod_cast (rfl : ((1 : ℕ+) : ℕ) = 1), one_mul]
        exact hle_H
      exact Nat.find_min' (exists_exact_J_cover T.toLossTable 1 H_t hHt_pos)
        ⟨Nat.one_le_pow 1 T.X T.hX, hfeas⟩
    have hbdd : BddBelow (Set.range (fun b' : ℕ+ =>
        log2 (K_J T.toLossTable b' H_t hHt_pos : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T.toLossTable b' H_t hHt_pos))
          (Nat.cast_nonneg _)⟩
    have hle0 : R_J T.toLossTable H_t hHt_pos ≤ 0 := by
      unfold R_J
      have h1 := ciInf_le hbdd 1
      rw [hKJ1] at h1
      simp only [Nat.cast_one, log2_one, zero_div] at h1
      exact h1
    exact le_antisymm hle0 (R_J_nonneg T.toLossTable H_t hHt_pos)
  let lam : ℚ := η t / (2 * D + η t)
  have hden_pos : 0 < 2 * D + η t := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hη_pos.le hden_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hmix_eq : lam * 0 + (1 - lam) * H_t = D := by
    dsimp [lam, H_t]
    field [hden_pos.ne']
  have hconv := R_J_time_sharing_convex T.toLossTable 0 H_t lam (le_refl 0) hHt_pos hlam0 hlam1
  have hcongr : ∀ {D₁ D₂ : ℚ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂), D₁ = D₂ →
      R_J T.toLossTable D₁ h1 = R_J T.toLossTable D₂ h2 := fun h1 h2 heq => by subst heq; rfl
  rw [hcongr _ hD0.le hmix_eq, hRH, mul_zero, add_zero] at hconv
  have hR1 : R_J T.toLossTable D hD0.le ≤
      (t : ℝ) * (η t : ℝ) / (2 * (D : ℝ) + (η t : ℝ)) := by
    have hlam_cast : (lam : ℝ) = (η t : ℝ) / (2 * (D : ℝ) + (η t : ℝ)) := by
      dsimp [lam]; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_left hR0 (Rat.cast_nonneg.mpr hlam0)
    have hcomb := le_trans hconv hmul
    rw [hlam_cast] at hcomb
    calc
      R_J T.toLossTable D hD0.le ≤ (η t : ℝ) / (2 * (D : ℝ) + (η t : ℝ)) * (t : ℝ) := hcomb
      _ = (t : ℝ) * (η t : ℝ) / (2 * (D : ℝ) + (η t : ℝ)) := by ring
  have h2D_pos : (0 : ℝ) < 2 * (D : ℝ) := by
    have : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD0
    linarith
  have hden_ge : 2 * (D : ℝ) ≤ 2 * (D : ℝ) + (η t : ℝ) := by
    have : (0 : ℝ) ≤ (η t : ℝ) := Rat.cast_nonneg.mpr hη_pos.le
    linarith
  have hnum_nn : 0 ≤ (t : ℝ) * (η t : ℝ) := by
    have : (0 : ℝ) ≤ (η t : ℝ) := Rat.cast_nonneg.mpr hη_pos.le
    positivity
  have hR2 : R_J T.toLossTable D hD0.le ≤ (B : ℝ) / (2 * (D : ℝ)) := by
    have h1 : (t : ℝ) * (η t : ℝ) / (2 * (D : ℝ) + (η t : ℝ)) ≤
        (t : ℝ) * (η t : ℝ) / (2 * (D : ℝ)) :=
      div_le_div_of_nonneg_left hnum_nn h2D_pos hden_ge
    have h2 : (t : ℝ) * (η t : ℝ) / (2 * (D : ℝ)) ≤ (B : ℝ) / (2 * (D : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hB_le) h2D_pos.le
    exact le_trans hR1 (le_trans h1 h2)
  exact ⟨hR1, hR2, by linarith⟩

/-- Unbounded-band side of §21.2 at arbitrary interior `0 < D < 1`:
    when `sup_t t * η(t) = ∞`, for any `(ρ, S)` with `S ≥ 2 * log2 |ρ.X|`, there exists `t`
    satisfying `m * 2^⌈S * (D / η(t) + 1/2)⌉ + |A| + 1 ≤ 2^t`, embedding `ρ` (at `d = 1/2`)
    cleanly into alphabet `2^t` via `metricExtensionTable` with zero-leakage padding in `Y`. -/
theorem metr_prescribed_band_unbounded_21_2 (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1)
    (η : ℕ → ℚ)
    (hη_valid : ∀ t : ℕ, 1 ≤ t → 0 < η t ∧ η t ≤ min D (1 - D) / 2)
    (hunbounded : ∀ C : ℚ, ∃ t : ℕ, 1 ≤ t ∧ C < (t : ℚ) * η t)
    (ρ : LossTable) (S : ℕ) (hS1 : 1 ≤ S)
    (hS_log : log2 (ρ.X : ℝ) ≤ (S : ℝ) * ((1 / 2 : ℚ) : ℝ)) :
    ∃ (t : ℕ) (ht : 1 ≤ t),
      let L_t := D - η t / 2
      let H_t := D + η t / 2
      let e := Nat.ceil ((S : ℝ) * ((D : ℝ) / (η t : ℝ) + 1 / 2))
      let N := 2 ^ e
      let Y := 2 ^ t - ρ.X * N
      have hLt0 : 0 < L_t := by
        have hb := hη_valid t ht
        have : η t ≤ D / 2 :=
          le_trans hb.2 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        dsimp [L_t]; linarith
      have hLtH : L_t < H_t := by dsimp [L_t, H_t]; linarith [(hη_valid t ht).1]
      have hH2L : H_t ≤ 2 * L_t := by
        have hb := hη_valid t ht
        have : η t ≤ D / 2 :=
          le_trans hb.2 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        dsimp [L_t, H_t]; linarith
      have hHt1 : H_t ≤ 1 := by
        have hb := hη_valid t ht
        have : η t ≤ (1 - D) / 2 :=
          le_trans hb.2 (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        dsimp [H_t]; linarith
      have hN2 : 2 ≤ N := by
        have hb := hη_valid t ht
        have hpos : 0 < (S : ℝ) * ((D : ℝ) / (η t : ℝ) + 1 / 2) := by
          have : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD0
          have : (0 : ℝ) < (η t : ℝ) := Rat.cast_pos.mpr hb.1
          have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
          positivity
        have he1 : 1 ≤ e := Nat.ceil_pos.mpr hpos
        dsimp [N]
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
      ρ.X * N + ρ.A + 1 ≤ 2 ^ t ∧
      let Tplus := metricExtensionTable ρ L_t H_t N Y (defaultSurj ρ.A Y ρ.hA)
        hLt0 hLtH hH2L hHt1 hN2
      Tplus.X = 2 ^ t ∧
      (∀ b : ℕ+, R_b Tplus.toLossTable b D = R_b ρ b (1 / 2)) ∧
      R_J Tplus.toLossTable D hD0.le = R_J ρ (1 / 2) (by norm_num) := by
  let K₀ : ℕ := ρ.X + ρ.A + 1
  let C : ℚ := 2 * (S : ℚ) * D + (S : ℚ) / 2 + (K₀ : ℚ) + 3
  obtain ⟨t, ht, ht_big⟩ := hunbounded C
  have hη_b := hη_valid t ht
  have hη_le_quarter : η t ≤ 1 / 4 := by
    have hmin_le : min D (1 - D) ≤ 1 / 2 := by
      rcases le_total D (1 / 2) with h | h
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    linarith [hη_b.2]
  let L_t := D - η t / 2
  let H_t := D + η t / 2
  let e := Nat.ceil ((S : ℝ) * ((D : ℝ) / (η t : ℝ) + 1 / 2))
  let N := 2 ^ e
  let Y := 2 ^ t - ρ.X * N
  have hLt0 : 0 < L_t := by
    have : η t ≤ D / 2 :=
      le_trans hη_b.2 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    dsimp [L_t]; linarith
  have hLtH : L_t < H_t := by dsimp [L_t, H_t]; linarith [hη_b.1]
  have hH2L : H_t ≤ 2 * L_t := by
    have : η t ≤ D / 2 :=
      le_trans hη_b.2 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    dsimp [L_t, H_t]; linarith
  have hHt1 : H_t ≤ 1 := by
    have : η t ≤ (1 - D) / 2 :=
      le_trans hη_b.2 (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    dsimp [H_t]; linarith
  have hη_posR : (0 : ℝ) < (η t : ℝ) := Rat.cast_pos.mpr hη_b.1
  have hD_posR : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD0
  have hN2 : 2 ≤ N := by
    have hpos : 0 < (S : ℝ) * ((D : ℝ) / (η t : ℝ) + 1 / 2) := by
      have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      positivity
    have he1 : 1 ≤ e := Nat.ceil_pos.mpr hpos
    dsimp [N]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
  have he_lt_t : e + K₀ ≤ t := by
    have hceil_lt : (e : ℝ) < (S : ℝ) * ((D : ℝ) / (η t : ℝ) + 1 / 2) + 1 :=
      Nat.ceil_lt_add_one (by
        have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
        positivity)
    have ht_η_R : (C : ℝ) < (t : ℝ) * (η t : ℝ) := by exact_mod_cast ht_big
    have hSD_lt : (S : ℝ) * ((D : ℝ) / (η t : ℝ)) < (t : ℝ) / 2 := by
      have h1 : 2 * (S : ℝ) * (D : ℝ) < (t : ℝ) * (η t : ℝ) := by
        have hC_ge : 2 * (S : ℝ) * (D : ℝ) ≤ (C : ℝ) := by
          dsimp [C]; push_cast
          have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
          have : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
          linarith
        linarith
      rw [mul_div_assoc', div_lt_div_iff₀ hη_posR (by norm_num)]
      linarith
    have hS2_lt : (S : ℝ) / 2 + (K₀ : ℝ) + 1 < (t : ℝ) / 2 := by
      have h1 : (t : ℝ) * (η t : ℝ) ≤ (t : ℝ) / 4 := by
        have hηR : (η t : ℝ) ≤ 1 / 4 := by
          have h_r : (η t : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.mpr hη_le_quarter
          push_cast at h_r
          exact h_r
        have := mul_le_mul_of_nonneg_left hηR (Nat.cast_nonneg t)
        linarith
      have hC_ge : (S : ℝ) / 2 + (K₀ : ℝ) + 3 ≤ (C : ℝ) := by
        dsimp [C]; push_cast
        have : 0 ≤ 2 * (S : ℝ) * (D : ℝ) := by positivity
        linarith
      linarith
    have hsumR : (e : ℝ) + (K₀ : ℝ) < (t : ℝ) := by linarith
    exact Nat.le_of_lt (by exact_mod_cast hsumR)
  have hpow_fit : ρ.X * N + ρ.A + 1 ≤ 2 ^ t := by
    have hK₀_pow : ρ.X + ρ.A + 1 ≤ 2 ^ K₀ := by
      dsimp [K₀]
      exact (Nat.lt_two_pow_self).le
    have hN1 : 1 ≤ N := by omega
    calc
      ρ.X * N + ρ.A + 1 ≤ ρ.X * N + (ρ.A + 1) * N := by
            have h1 : ρ.A + 1 ≤ (ρ.A + 1) * N := Nat.le_mul_of_pos_right _ (by omega)
            omega
      _ = (ρ.X + ρ.A + 1) * N := by ring
      _ ≤ 2 ^ K₀ * 2 ^ e := Nat.mul_le_mul_right N hK₀_pow
      _ = 2 ^ (e + K₀) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) he_lt_t
  refine ⟨t, ht, hpow_fit, ?_, ?_, ?_⟩
  · dsimp [metricExtensionTable, Y]
    exact Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) hpow_fit))
  · intro b
    let P_t : ℚ := L_t / (H_t - L_t)
    have hP_eq : (P_t : ℝ) + 1 = (D : ℝ) / (η t : ℝ) + 1 / 2 := by
      have hHL_eq : H_t - L_t = η t := by dsimp [L_t, H_t]; ring
      dsimp [P_t]
      rw [hHL_eq]
      dsimp [L_t]
      push_cast
      field [hη_posR.ne']
    have he_eq : e = Nat.ceil ((S : ℝ) * ((P_t : ℝ) + 1)) := by
      dsimp [e]; rw [hP_eq]
    have hP_pos : 0 < P_t := div_pos hLt0 (sub_pos.mpr hLtH)
    have h21_1 := (ceil_tag_count_satisfies_21_1 (S : ℝ) P_t (by exact_mod_cast hS1) hP_pos).2
    rw [← he_eq] at h21_1
    have hY_ge : ρ.A + 1 ≤ Y := by dsimp [Y]; omega
    have hπ := defaultSurj_surjective ρ.A Y ρ.hA (by omega)
    have htr := (metric_extension_moment_transfer ρ L_t H_t N Y (defaultSurj ρ.A Y ρ.hA) hπ
      hLt0 hLtH hH2L hHt1 hN2 hY_ge (S : ℝ) (Nat.cast_nonneg S) h21_1 (1 / 2)
      (by norm_num) (by norm_num) hS_log).1 b
    have hD_eq : L_t + (H_t - L_t) * (1 / 2 : ℚ) = D := by
      dsimp [L_t, H_t]; ring
    rwa [hD_eq] at htr
  · let P_t : ℚ := L_t / (H_t - L_t)
    have hP_eq : (P_t : ℝ) + 1 = (D : ℝ) / (η t : ℝ) + 1 / 2 := by
      have hHL_eq : H_t - L_t = η t := by dsimp [L_t, H_t]; ring
      dsimp [P_t]
      rw [hHL_eq]
      dsimp [L_t]
      push_cast
      field [hη_posR.ne']
    have he_eq : e = Nat.ceil ((S : ℝ) * ((P_t : ℝ) + 1)) := by
      dsimp [e]; rw [hP_eq]
    have hP_pos : 0 < P_t := div_pos hLt0 (sub_pos.mpr hLtH)
    have h21_1 := (ceil_tag_count_satisfies_21_1 (S : ℝ) P_t (by exact_mod_cast hS1) hP_pos).2
    rw [← he_eq] at h21_1
    have hY_ge : ρ.A + 1 ≤ Y := by dsimp [Y]; omega
    have hπ := defaultSurj_surjective ρ.A Y ρ.hA (by omega)
    have htr := (metric_extension_moment_transfer ρ L_t H_t N Y (defaultSurj ρ.A Y ρ.hA) hπ
      hLt0 hLtH hH2L hHt1 hN2 hY_ge (S : ℝ) (Nat.cast_nonneg S) h21_1 (1 / 2)
      (by norm_num) (by norm_num) hS_log).2.1
    have hD_eq : L_t + (H_t - L_t) * (1 / 2 : ℚ) = D := by
      dsimp [L_t, H_t]; ring
    let Tplus := metricExtensionTable ρ L_t H_t N Y (defaultSurj ρ.A Y ρ.hA)
      hLt0 hLtH hH2L hHt1 hN2
    have hcongr : ∀ {D₁ D₂ : ℚ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂), D₁ = D₂ →
        R_J Tplus.toLossTable D₁ h1 = R_J Tplus.toLossTable D₂ h2 := by
      intro D₁ D₂ h1 h2 heq; subst heq; rfl
    rw [← hcongr _ hD0.le hD_eq]
    exact htr

end PrescribedBandwidth

/-! ## Section 5: Exact `54×54` Metric Witness (§21.4) -/

section Witness54

/-- Base `3×2×2` path-graph conflict loss table (`m = 3, Q = 2, A = 2`) for the
    `54×54` metric witness (§21.4). -/
def base54 : LossTable where
  X := 3
  Q := 2
  A := 2
  hX := by decide
  hQ := by decide
  hA := by decide
  c := fun x q a =>
    if q.1 = 0 then
      if (a.1 = 0 ∧ x.1 = 0) ∨ (a.1 = 1 ∧ x.1 = 1) then 1 else 0
    else
      if (a.1 = 0 ∧ x.1 = 1) ∨ (a.1 = 1 ∧ x.1 = 2) then 1 else 0
  h_bounds := fun x q a => by
    fin_cases q <;> split_ifs <;> norm_num
  h_row_min := fun x q => by
    fin_cases x <;> fin_cases q
    · exact ⟨⟨1, by decide⟩, by simp⟩
    · exact ⟨⟨0, by decide⟩, by simp⟩
    · exact ⟨⟨0, by decide⟩, by simp⟩
    · exact ⟨⟨1, by decide⟩, by simp⟩
    · exact ⟨⟨0, by decide⟩, by simp⟩
    · exact ⟨⟨0, by decide⟩, by simp⟩

/-- Exact rate evaluation and positivity for `base54` at `d = 2/5` (`1 - h₂(2/5) > 0`). -/
theorem base54_rate_formula :
    R_J base54 (2 / 5) (by norm_num) = 1 - binEntropy (2 / 5) ∧
    R_C base54 (2 / 5) (by norm_num) = 1 - binEntropy (2 / 5) ∧
    R_L base54 (2 / 5) (by norm_num) = 1 - binEntropy (2 / 5) ∧
    (∀ b : ℕ+, R_b base54 b (2 / 5) / (b.1 : ℝ) = 1 - binEntropy (2 / 5)) ∧
    0 < 1 - binEntropy (2 / 5) := by
  let edge54 : Fin 3 → Fin 3 → Bool := fun i j => (i.1 + 1 == j.1) || (j.1 + 1 == i.1)
  have hsymm : ∀ i j, edge54 i j = edge54 j i := fun i j => by
    fin_cases i <;> fin_cases j <;> rfl
  have hirrefl : ∀ i, edge54 i i = false := fun i => by
    fin_cases i <;> rfl
  let H54 := indepHypergraph edge54 hirrefl
  have hfrac2 : fracCover H54 = 2 := by
    apply le_antisymm
    · let S02 : Finset (Fin 3) := {0, 2}
      let S1 : Finset (Fin 3) := {1}
      have hS02 : S02 ∈ H54.edges := by
        dsimp [H54, indepHypergraph]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hi j hj => ?_⟩
        simp only [S02, Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl
      have hS1 : S1 ∈ H54.edges := by
        dsimp [H54, indepHypergraph]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hi j hj => ?_⟩
        simp only [S1, Finset.mem_singleton] at hi hj
        subst hi; subst hj; rfl
      have hne : S02 ≠ S1 := by
        intro h
        have h0 : (0 : Fin 3) ∈ S1 := h ▸ (by simp [S02])
        simp [S1] at h0
      let z : Finset (Fin 3) → ℝ := fun S => if S = S02 ∨ S = S1 then 1 else 0
      have hz : IsFracCover H54 z := by
        refine ⟨fun S => by dsimp [z]; split_ifs <;> norm_num, fun S hS => ?_, fun x => ?_⟩
        · have hnot : ¬ (S = S02 ∨ S = S1) := by
            rintro (rfl | rfl)
            · exact hS hS02
            · exact hS hS1
          simp only [z, hnot, ↓reduceIte]
        · fin_cases x
          · have h1 : z S02 = 1 := by simp [z]
            have hle := Finset.single_le_sum (s := H54.edges)
              (f := fun S => if (0 : Fin 3) ∈ S then z S else 0)
              (fun S _ => by dsimp [z]; split_ifs <;> norm_num) hS02
            have h0in : (0 : Fin 3) ∈ S02 := by simp [S02]
            simp only [h0in, ↓reduceIte, h1] at hle
            exact hle
          · have h1 : z S1 = 1 := by simp [z]
            have hle := Finset.single_le_sum (s := H54.edges)
              (f := fun S => if (1 : Fin 3) ∈ S then z S else 0)
              (fun S _ => by dsimp [z]; split_ifs <;> norm_num) hS1
            have h1in : (1 : Fin 3) ∈ S1 := by simp [S1]
            simp only [h1in, ↓reduceIte, h1] at hle
            exact hle
          · have h1 : z S02 = 1 := by simp [z]
            have hle := Finset.single_le_sum (s := H54.edges)
              (f := fun S => if (2 : Fin 3) ∈ S then z S else 0)
              (fun S _ => by dsimp [z]; split_ifs <;> norm_num) hS02
            have h2in : (2 : Fin 3) ∈ S02 := by simp [S02]
            simp only [h2in, ↓reduceIte, h1] at hle
            exact hle
      have hz_sum : ∑ S ∈ H54.edges, z S = 2 := by
        have hsplit : ∀ S : Finset (Fin 3),
            z S = (if S = S02 then (1 : ℝ) else 0) + (if S = S1 then (1 : ℝ) else 0) := by
          intro S
          dsimp [z]
          by_cases h1 : S = S02
          · subst h1; simp [hne]
          · by_cases h2 : S = S1
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [hS02, hS1, ↓reduceIte]
        norm_num
      rw [← hz_sum]
      exact csInf_le ⟨0, fun v ⟨z', hz', hv⟩ => hv ▸ Finset.sum_nonneg (fun S _ => hz'.1 S)⟩
        ⟨z, hz, rfl⟩
    · let w : Fin 3 → ℝ := fun x => if x.1 = 1 then 1 / 2 else 1 / 4
      have hw : IsProbDist w :=
        ⟨fun x => by dsimp [w]; split_ifs <;> norm_num, by
          rw [Fin.sum_univ_three]; dsimp [w]; norm_num⟩
      have hmaxW : ∀ S ∈ H54.edges, ∑ x ∈ S, w x ≤ 1 / 2 := by
        intro S hS
        have hS_ind := (Finset.mem_filter.mp hS).2
        by_cases h1 : (1 : Fin 3) ∈ S
        · have hS_eq : S = {1} := by
            ext x
            rw [Finset.mem_singleton]
            constructor
            · intro hx
              fin_cases x
              · have he := hS_ind 0 hx 1 h1; simp [edge54] at he
              · rfl
              · have he := hS_ind 2 hx 1 h1; simp [edge54] at he
            · intro hx; subst hx; exact h1
          rw [hS_eq, Finset.sum_singleton]
          dsimp [w]; norm_num
        · have hsub : S ⊆ ({0, 2} : Finset (Fin 3)) := by
            intro x hx
            fin_cases x
            · simp
            · exact False.elim (h1 hx)
            · simp
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw.1 x)
          have hne02 : (0 : Fin 3) ≠ 2 := by decide
          rw [Finset.sum_pair hne02] at hle
          dsimp [w] at hle
          norm_num at hle
          exact hle
      obtain ⟨_, hweak⟩ := fracCover_weak_duality base54.hX H54 w hw
      have hne : H54.edges.Nonempty :=
        let ⟨F0, hF0, _⟩ := H54.covers_all 0
        ⟨F0, hF0⟩
      have hmax_le : H54.edges.sup' hne (fun F => ∑ x ∈ F, w x) ≤ 1 / 2 :=
        Finset.sup'_le _ _ (fun F hF => hmaxW F hF)
      have hfc_nn : 0 ≤ fracCover H54 :=
        le_csInf (UMT2.fracCover_set_nonempty H54)
          (fun v ⟨z', hz', hv⟩ => hv ▸ Finset.sum_nonneg (fun S _ => hz'.1 S))
      have h12 : 1 ≤ fracCover H54 * (1 / 2 : ℝ) :=
        le_trans hweak (mul_le_mul_of_nonneg_left hmax_le hfc_nn)
      linarith
  have hspec : SinglePriceConflictSpec base54 1 2 :=
    { edge := edge54
      hsymm := hsymm
      hirrefl := hirrefl
      ht_eq := hfrac2.symm
      ht_ge2 := le_rfl
      hpair := fun x₁ x₂ hx => by
        fin_cases x₁ <;> fin_cases x₂
        · exact absurd hx (by decide)
        · exact ⟨(0 : Fin 2), fun a => by fin_cases a <;> simp [base54]⟩
        · exact absurd hx (by decide)
        · exact ⟨(0 : Fin 2), fun a => by fin_cases a <;> simp [base54]⟩
        · exact absurd hx (by decide)
        · exact ⟨(1 : Fin 2), fun a => by fin_cases a <;> simp [base54]⟩
        · exact absurd hx (by decide)
        · exact ⟨(1 : Fin 2), fun a => by fin_cases a <;> simp [base54]⟩
        · exact absurd hx (by decide)
      his_zero := fun S hS q => by
        have hq_eq : q = ⟨0, base54.hQ⟩ ∨ q = ⟨1, by decide⟩ := by
          rcases q with ⟨qv, hqv⟩
          have hv : qv = 0 ∨ qv = 1 := by
            change qv < 2 at hqv
            omega
          rcases hv with rfl | rfl <;> [left; right] <;> rfl
        rcases hq_eq with rfl | rfl
        · by_cases h0 : (⟨0, base54.hX⟩ : Fin base54.X) ∈ S
          · refine ⟨⟨1, by decide⟩, fun x hx => ?_,
              fun x => by exact_mod_cast (base54.h_bounds x ⟨0, base54.hQ⟩ ⟨1, by decide⟩).2⟩
            have hx1 : x ≠ ⟨1, by decide⟩ := by
              intro heq
              rw [heq] at hx
              have he := hS ⟨0, base54.hX⟩ h0 ⟨1, by decide⟩ hx
              exact absurd he (by decide)
            have hv : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
            have hc0 : base54.c x ⟨0, base54.hQ⟩ ⟨1, by decide⟩ = 0 := by
              dsimp [base54]
              split_ifs <;> first | rfl | (exfalso; simp_all)
            rw [hc0, Rat.cast_zero]
          · refine ⟨⟨0, base54.hA⟩, fun x hx => ?_,
              fun x => by exact_mod_cast (base54.h_bounds x ⟨0, base54.hQ⟩ ⟨0, base54.hA⟩).2⟩
            have hx0 : x ≠ ⟨0, base54.hX⟩ := fun heq => h0 (heq ▸ hx)
            have hv : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
            have hc0 : base54.c x ⟨0, base54.hQ⟩ ⟨0, base54.hA⟩ = 0 := by
              dsimp [base54]
              split_ifs <;> first | rfl | (exfalso; simp_all)
            rw [hc0, Rat.cast_zero]
        · by_cases h1 : (⟨1, by decide⟩ : Fin base54.X) ∈ S
          · refine ⟨⟨1, by decide⟩, fun x hx => ?_,
              fun x => by exact_mod_cast (base54.h_bounds x ⟨1, by decide⟩ ⟨1, by decide⟩).2⟩
            have hx2 : x ≠ ⟨2, by decide⟩ := by
              intro heq
              rw [heq] at hx
              have he := hS ⟨1, by decide⟩ h1 ⟨2, by decide⟩ hx
              exact absurd he (by decide)
            have hv : x.1 ≠ 2 := fun h => hx2 (Fin.ext h)
            have hc0 : base54.c x ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 := by
              dsimp [base54]
              split_ifs <;> first | rfl | (exfalso; simp_all)
            rw [hc0, Rat.cast_zero]
          · refine ⟨⟨0, base54.hA⟩, fun x hx => ?_,
              fun x => by exact_mod_cast (base54.h_bounds x ⟨1, by decide⟩ ⟨0, base54.hA⟩).2⟩
            have hx1 : x ≠ ⟨1, by decide⟩ := fun heq => h1 (heq ▸ hx)
            have hv : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
            have hc0 : base54.c x ⟨1, by decide⟩ ⟨0, base54.hA⟩ = 0 := by
              dsimp [base54]
              split_ifs <;> first | rfl | (exfalso; simp_all)
            rw [hc0, Rat.cast_zero]
      hunif_half := fun q => by
        refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, ?_⟩, fun x => ?_⟩
        · change ∑ _a : Fin 2, (1 / 2 : ℝ) = 1
          rw [Fin.sum_univ_two]; norm_num
        · change ∑ a : Fin 2, (1 / 2 : ℝ) * (base54.c x q a : ℝ) ≤ 1 / 2
          have hsum_q : base54.c x q ⟨0, base54.hA⟩ + base54.c x q ⟨1, by decide⟩ ≤ 1 := by
            dsimp [base54]
            by_cases hq0 : q.1 = 0
            · simp only [hq0, ↓reduceIte]
              split_ifs with h1 h2
              · exfalso
                rcases h1 with ⟨_, hx0⟩ | ⟨h01, _⟩
                · rcases h2 with ⟨h10, _⟩ | ⟨_, hx1⟩ <;> omega
                · omega
              · norm_num
              · norm_num
              · norm_num
            · simp only [hq0, ↓reduceIte]
              split_ifs with h1 h2
              · exfalso
                rcases h1 with ⟨_, hx1⟩ | ⟨h01, _⟩
                · rcases h2 with ⟨h10, _⟩ | ⟨_, hx2⟩ <;> omega
                · omega
              · norm_num
              · norm_num
              · norm_num
          have hsum_r : (1 / 2 : ℝ) * (base54.c x q ⟨0, base54.hA⟩ : ℝ) +
              (1 / 2 : ℝ) * (base54.c x q ⟨1, by decide⟩ : ℝ) ≤ 1 / 2 := by
            have h1 : (base54.c x q ⟨0, base54.hA⟩ : ℝ) +
                (base54.c x q ⟨1, by decide⟩ : ℝ) ≤ 1 := by exact_mod_cast hsum_q
            linarith
          rw [Fin.sum_univ_two]
          exact hsum_r }
  obtain ⟨hRJ, hRC, hRL, hRb⟩ :=
    theorem_G_full base54 1 one_pos 2 hspec (2 / 5) (by norm_num) (by norm_num)
  have hFt : F_t 2 (((2 / 5 : ℚ) : ℝ) / 1) = 1 - binEntropy (2 / 5) := by
    have hdiv : (((2 / 5 : ℚ) : ℝ) / 1) = (2 / 5 : ℝ) := by norm_num
    rw [hdiv]
    unfold F_t
    have hn0 : ¬ ((2 / 5 : ℝ) ≤ 0) := by norm_num
    have hle12 : (2 / 5 : ℝ) ≤ 1 / (2 : ℝ) := by norm_num
    simp only [hn0, hle12, ↓reduceIte]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [log2_two, h21, log2_one]
    ring
  have hpos : 0 < 1 - binEntropy (2 / 5) := by
    have hbin :
        binEntropy (2 / 5) = -((2 / 5 : ℝ) * log2 (2 / 5) + (3 / 5 : ℝ) * log2 (3 / 5)) := by
      unfold binEntropy shannonEntropy
      rw [Fintype.sum_bool]
      dsimp only
      have hf : (if (false : Bool) then (2 / 5 : ℝ) else 1 - 2 / 5) = 3 / 5 := by
        rw [show (if (false : Bool) then (2 / 5 : ℝ) else 1 - 2 / 5) = 1 - 2 / 5 from rfl]
        norm_num
      have h1 : (2 / 5 : ℝ) ≠ 0 := by norm_num
      have h2 : (3 / 5 : ℝ) ≠ 0 := by norm_num
      simp only [hf, h1, h2, ↓reduceIte]
    have h5 : 5 * (1 - binEntropy (2 / 5)) = log2 ((3456 : ℝ) / 3125) := by
      rw [hbin, log2_div_sub (by norm_num) (by norm_num),
        log2_div_sub (by norm_num) (by norm_num),
        log2_div_sub (by norm_num) (by norm_num)]
      have h3456 : (3456 : ℝ) = (2 : ℝ) ^ 7 * (3 : ℝ) ^ 3 := by norm_num
      have h3125 : (3125 : ℝ) = (5 : ℝ) ^ 5 := by norm_num
      rw [h3456, h3125, log2_mul_add (by positivity) (by positivity),
        log2_pow_eq (by norm_num) 7, log2_pow_eq (by norm_num) 3,
        log2_pow_eq (by norm_num) 5, log2_two]
      ring
    have hlog_pos : 0 < log2 ((3456 : ℝ) / 3125) := by
      unfold log2
      exact div_pos (Real.log_pos (by norm_num)) log_two_pos
    linarith
  refine ⟨?_, ?_, ?_, ?_, hpos⟩
  · rw [hRJ, hRC, hRL, hFt]
  · rw [hRC, hRL, hFt]
  · rw [hRL, hFt]
  · intro b; rw [hRb b, hFt]

/-- Exact `54×54` metric witness (`§21.4`) obtained by extending `base54` (`3×2×2`)
    with `L = 1/2`, `H = 1`, `N = 17`, `Y = 3`, and `π = defaultSurj 2 3`. -/
def witness54Table : MetricLossTable :=
  metricExtensionTable base54 (1 / 2) 1 17 3 (defaultSurj 2 3 (by decide))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Verification of the `54×54` metric witness (`§21.4`): exact dimensions `54 × 2 × 54`,
    `(21.1)` equality `1/17 + 16/(17*256) = 1/16`, `InMetricClassLH (1/2) 1`, and
    `R_J = R_C = R_L = R_b / b = 1 - h₂(2/5) > 0` at `D = 7/10`. -/
theorem witness_54x54_metric :
    witness54Table.X = 54 ∧
    witness54Table.Q = 2 ∧
    witness54Table.A = 54 ∧
    1 / (17 : ℝ) + (1 - 1 / (17 : ℝ)) * (2 : ℝ) ^ (-(4 : ℝ) * ((1 : ℝ) + 1)) = 1 / 16 ∧
    (2 : ℝ) ^ (-(4 : ℝ) * (1 : ℝ)) = 1 / 16 ∧
    InMetricClassLH (1 / 2) 1 witness54Table ∧
    (∀ i q, witness54Table.c i q i = 0) ∧
    (∀ i j q, witness54Table.c i q j = witness54Table.c j q i) ∧
    (∀ i j k q, witness54Table.c i q k ≤ witness54Table.c i q j + witness54Table.c j q k) ∧
    R_J witness54Table.toLossTable (7 / 10) (by norm_num) = 1 - binEntropy (2 / 5) ∧
    R_C witness54Table.toLossTable (7 / 10) (by norm_num) = 1 - binEntropy (2 / 5) ∧
    R_L witness54Table.toLossTable (7 / 10) (by norm_num) = 1 - binEntropy (2 / 5) ∧
    (∀ b : ℕ+, R_b witness54Table.toLossTable b (7 / 10) / (b.1 : ℝ) = 1 - binEntropy (2 / 5)) ∧
    0 < 1 - binEntropy (2 / 5) := by
  have hπ : Function.Surjective (defaultSurj 2 3 (by decide)) :=
    defaultSurj_surjective 2 3 (by decide) (by decide)
  have hY : base54.A + 1 ≤ 3 := by decide
  have hax := metric_extension_axioms base54 (1 / 2) 1 17 3 (defaultSurj 2 3 (by decide)) hπ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hY
  have hbin : ∀ x q a, base54.c x q a = 0 ∨ base54.c x q a = 1 := by
    intro x q a
    dsimp [base54]
    split_ifs <;> norm_num
  have hLH : InMetricClassLH (1 / 2) 1 witness54Table := hax.2.2.2.2.2.2.2 hbin
  have h21_eq1 :
      1 / (17 : ℝ) + (1 - 1 / (17 : ℝ)) * (2 : ℝ) ^ (-(4 : ℝ) * ((1 : ℝ) + 1)) = 1 / 16 := by
    have hpow : (2 : ℝ) ^ (-(4 : ℝ) * ((1 : ℝ) + 1)) = (2 : ℝ) ^ (-8 : ℝ) := by norm_num
    rw [hpow, show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have h21_eq2 : (2 : ℝ) ^ (-(4 : ℝ) * (1 : ℝ)) = 1 / 16 := by
    rw [show -(4 : ℝ) * (1 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have h21_1 :
      1 / (17 : ℝ) + (1 - 1 / (17 : ℝ)) *
          (2 : ℝ) ^ (-(4 : ℝ) * (((1 / 2 : ℚ) / (1 - 1 / 2) : ℚ) + 1)) ≤
        (2 : ℝ) ^ (-(4 : ℝ) * ((1 / 2 : ℚ) / (1 - 1 / 2) : ℚ)) := by
    have hP : ((1 / 2 : ℚ) / (1 - 1 / 2) : ℚ) = 1 := by norm_num
    rw [hP]
    simp only [Rat.cast_one]
    rw [h21_eq1, h21_eq2]
  have hS_log : log2 (base54.X : ℝ) ≤ (4 : ℝ) * ((2 / 5 : ℚ) : ℝ) := by
    have hX3 : (base54.X : ℝ) = 3 := by simp [base54]
    rw [hX3]
    have hpow : (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 := by norm_num
    have hlog := log2_le_log2 (by positivity : 0 < (3 : ℝ) ^ 5) hpow
    rw [log2_pow_eq (by norm_num) 5, log2_pow_eq (by norm_num) 8, log2_two] at hlog
    push_cast
    norm_num at hlog
    linarith
  have htr := metric_extension_moment_transfer base54 (1 / 2) 1 17 3
    (defaultSurj 2 3 (by decide)) hπ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hY (4 : ℝ) (by norm_num) h21_1 (2 / 5) (by norm_num) (by norm_num) hS_log
  have h710 : (1 / 2 : ℚ) + (1 - 1 / 2) * (2 / 5 : ℚ) = 7 / 10 := by norm_num
  have hcongr_J : ∀ {D₁ D₂ : ℚ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂), D₁ = D₂ →
      R_J witness54Table.toLossTable D₁ h1 = R_J witness54Table.toLossTable D₂ h2 := by
    intro D₁ D₂ h1 h2 heq; subst heq; rfl
  have hcongr_C : ∀ {D₁ D₂ : ℚ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂), D₁ = D₂ →
      R_C witness54Table.toLossTable D₁ h1 = R_C witness54Table.toLossTable D₂ h2 := by
    intro D₁ D₂ h1 h2 heq; subst heq; rfl
  have hcongr_L : ∀ {D₁ D₂ : ℚ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂), D₁ = D₂ →
      R_L witness54Table.toLossTable D₁ h1 = R_L witness54Table.toLossTable D₂ h2 := by
    intro D₁ D₂ h1 h2 heq; subst heq; rfl
  obtain ⟨hb_RJ, hb_RC, hb_RL, hb_Rb, hpos⟩ := base54_rate_formula
  refine ⟨rfl, rfl, rfl, h21_eq1, h21_eq2, hLH, hax.1, hax.2.1, hax.2.2.1,
    ?_, ?_, ?_, ?_, hpos⟩
  · rw [← hcongr_J (by norm_num) (by norm_num) h710]
    dsimp only [witness54Table]
    rw [htr.2.1, hb_RJ]
  · rw [← hcongr_C (by norm_num) (by norm_num) h710]
    dsimp only [witness54Table]
    rw [htr.2.2.1, hb_RC]
  · rw [← hcongr_L (by norm_num) (by norm_num) h710]
    dsimp only [witness54Table]
    rw [htr.2.2.2, hb_RL]
  · intro b
    rw [← h710]
    dsimp only [witness54Table]
    rw [htr.1 b, hb_Rb b]

end Witness54

end UMT2
