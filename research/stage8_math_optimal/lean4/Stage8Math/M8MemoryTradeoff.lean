import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Stage 8 Math Lab: Certified M8 & T5–T8 Memory–Re-Measurement Tradeoff (`Stage8Math.M8MemoryTradeoff`)

Self-contained, zero-`sorry`, standard-axioms-only Lean 4.36.0 formalization of all 27 named
root theorems (extending the 16 pre-staged kernels in `M8Kernels.lean` with all new council-
and falsifier-hardened v2.1 theorems from `M8_DRAFT.md` §5):

1. **CVaR, Support-Hit, Single-TV Coupling, Gaussian $\chi^2_1$ DV & Alternating-Sign Kernels
   (Theorems 1–2)**:
   - `cvar_kernel_energy_avg_bound`, `cvar_zero_leak_bound`, `cvar_global_floor_bound`,
     `cvar_localized_sidelobe_bound`, `support_hit_count_bound`, `k_min_cvar_lower`
   - `charge_one_tv_hybrid`: exact single-TV hybrid exchange inequality (no factor-of-2 TV
     doubling) + event-specific binary relative entropy monotonicity `d(a₁ ‖ b₂) ≤ d(a₂ ‖ b₁)`.
   - `gaussian_chi2_dv_multiplier`: exact Laurent–Massart / $\chi^2_1$ cumulant inequality
     `-½ ln(1 - 2λ) - λ ≤ λ²/(1 - 2λ)` and global optimum `1 + 2√t + 2t`.
   - `multi_active_markov_survival`: exact finite-sample combinatorial elimination lemma +
     `3 p_l` Markov survival bound for arbitrary `k_act ≥ 1` active stride-`W` representatives.
   - `full_circle_alternating_kl_lower`: exact shift-averaged KL identity on `Fin W` and
     matching `K ≥ 4 ν² W Δ² / (1 - η)² ≥ 2 ν² W Δ² / (1 - η)²` lower bound.
2. **Complete 3-Region Gaussian Water-Filling & 4-Tier Binary Hierarchy (Theorems 3–4)**:
   - `gaussian_waterfilling_regime1_opt`, `gaussian_waterfilling_regime2_opt`,
     `phase_boundary_rho_star_gauss`, `blind_fusion_strictly_worse_than_wz`,
     `fusion_phase_boundary_exact`
   - `three_region_phase_diagram_exact`: exact Region A archival dominance (`b ≤ b_min`),
     Region B transient-limited crossover (`b_min < b < c/α`, strict `s_*^(I) < s_*^(II)`),
     Region C equalized crossover (`b ≥ c/α`), and exact continuous join at `b = c/α`.
   - `binary_blind_fusion_llr_cutoff`: exact Bayes LLR `> 1` cutoff for all `p_c ≤ p < 1/2`
     and every observation `y ∈ ℝ`.
   - `binary_wz_strictly_between_twosided_and_ra`: exact strict binary hierarchy
     `H₂(p) - H₂(q) < H₂(p ⋆ q) - H₂(q) < 1 - H₂(q)` for `0 < q < p < 1/2`.
3. **T7 Hidden Reference Provenance & BPSK Non-Gaussian Break (Theorem 5)**:
   - `t7_confounding_line_iff`, `t7_confounding_negative_weight_exists`,
     `t7_bhattacharyya_nonneg`, `t7_bhattacharyya_eq_zero_iff`,
     `t7_dup_nll_bounds`, `t7_mis_gt_dup_nll`, `t7_stale_nll_pos`,
     `t7_law_of_total_variance`, `bpsk_fourth_mixed_cumulant`.
-/

namespace Stage8Math.M8MemoryTradeoff

open scoped BigOperators

/-! ## Section 1: CVaR, Support-Hit, Single-TV, Gaussian $\chi^2_1$ & Alternating-Sign Kernels -/

/-- CVaR-style upper functional `u + (B/N) * ∑ d, max ((g d)^2 - u) 0` on `Fin N`. -/
noncomputable def cvarObj {N : ℕ} (g : Fin N → ℝ) (B : ℕ) (u : ℝ) : ℝ :=
  u + ((B : ℝ) / (N : ℝ)) * ∑ d : Fin N, max ((g d) ^ 2 - u) 0

/-- **Theorem 1 (`cvar_kernel_energy_avg_bound`)**:
For ANY shift-invariant kernel `g : Fin N → ℝ` (`N ≥ 1`), ANY alphabet size `B`, ANY joint
encoder `c : Fin N → Fin B`, ANY probe map `probe : Fin B → Fin N`, and ANY `u : ℝ`,
the uniform average over `a : Fin N` of `(g (probe (c a) - a))^2` is bounded by
`cvarObj g B u`. -/
theorem cvar_kernel_energy_avg_bound {N B : ℕ} [NeZero N]
    (g : Fin N → ℝ) (c : Fin N → Fin B) (probe : Fin B → Fin N) (u : ℝ) :
    (1 / (N : ℝ)) * ∑ a : Fin N, (g (probe (c a) - a)) ^ 2 ≤ cvarObj g B u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpt : ∀ a : Fin N,
      (g (probe (c a) - a)) ^ 2 ≤
        u + ∑ j : Fin B, max ((g (probe j - a)) ^ 2 - u) 0 := by
    intro a
    have h1 : (g (probe (c a) - a)) ^ 2 ≤ u + max ((g (probe (c a) - a)) ^ 2 - u) 0 := by
      have hm : (g (probe (c a) - a)) ^ 2 - u ≤ max ((g (probe (c a) - a)) ^ 2 - u) 0 :=
        le_max_left _ _
      linarith
    have h2 : max ((g (probe (c a) - a)) ^ 2 - u) 0 ≤
        ∑ j : Fin B, max ((g (probe j - a)) ^ 2 - u) 0 :=
      Finset.single_le_sum (f := fun j : Fin B => max ((g (probe j - a)) ^ 2 - u) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ (c a))
    linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_comm] at hsum
  have hshift : ∀ j : Fin B,
      ∑ a : Fin N, max ((g (probe j - a)) ^ 2 - u) 0 =
        ∑ d : Fin N, max ((g d) ^ 2 - u) 0 := fun j =>
    Equiv.sum_comp (Equiv.subLeft (probe j)) (fun d => max ((g d) ^ 2 - u) 0)
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  unfold cvarObj
  have hrhs : (1 / (N : ℝ)) * ((N : ℝ) * u + (B : ℝ) * ∑ d : Fin N, max ((g d) ^ 2 - u) 0) =
      u + ((B : ℝ) / (N : ℝ)) * ∑ d : Fin N, max ((g d) ^ 2 - u) 0 := by
    field_simp [hN_pos.ne']
  linarith

/-- **Theorem 2 (`cvar_zero_leak_bound`)**:
If `g d = 1` at `d = 0` and `0` elsewhere, the CVaR envelope achieves `min 1 (B / N)`. -/
theorem cvar_zero_leak_bound {N B : ℕ} [NeZero N] (g : Fin N → ℝ)
    (hg0 : g 0 = 1) (hg_other : ∀ d : Fin N, d ≠ 0 → g d = 0) :
    ∃ u : ℝ, 0 ≤ u ∧ cvarObj g B u ≤ min 1 ((B : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  by_cases hBN : (B : ℝ) ≤ (N : ℝ)
  · refine ⟨0, le_rfl, ?_⟩
    have hmin : min 1 ((B : ℝ) / (N : ℝ)) = (B : ℝ) / (N : ℝ) :=
      min_eq_right ((div_le_one hN_pos).mpr hBN)
    rw [hmin]
    unfold cvarObj
    have hsum : ∑ d : Fin N, max ((g d) ^ 2 - 0) 0 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin N)]
      · simp [hg0]
      · intro d _ hd
        simp [hg_other d hd]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    rw [hsum]
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    have hmin : min 1 ((B : ℝ) / (N : ℝ)) = 1 :=
      min_eq_left ((one_le_div hN_pos).mpr (le_of_not_ge hBN))
    rw [hmin]
    unfold cvarObj
    have hsum : ∑ d : Fin N, max ((g d) ^ 2 - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hd : d = 0
      · subst hd; simp [hg0]
      · rw [hg_other d hd]
        norm_num
    rw [hsum]
    linarith

/-- **Theorem 3 (`cvar_global_floor_bound`)**:
If `(g 0)^2 = 1` and `(g d)^2 = η^2` for `d ≠ 0` (`0 ≤ η ≤ 1`), the CVaR envelope achieves
`η^2 + (1 - η^2) * min 1 (B / N)`. -/
theorem cvar_global_floor_bound {N B : ℕ} [NeZero N] (g : Fin N → ℝ) (η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hg0 : (g 0) ^ 2 = 1) (hg_other : ∀ d : Fin N, d ≠ 0 → (g d) ^ 2 = η ^ 2) :
    ∃ u : ℝ, 0 ≤ u ∧ cvarObj g B u ≤ η ^ 2 + (1 - η ^ 2) * min 1 ((B : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  by_cases hBN : (B : ℝ) ≤ (N : ℝ)
  · refine ⟨η ^ 2, sq_nonneg η, ?_⟩
    have hmin : min 1 ((B : ℝ) / (N : ℝ)) = (B : ℝ) / (N : ℝ) :=
      min_eq_right ((div_le_one hN_pos).mpr hBN)
    rw [hmin]
    unfold cvarObj
    have hsum : ∑ d : Fin N, max ((g d) ^ 2 - η ^ 2) 0 = 1 - η ^ 2 := by
      rw [Finset.sum_eq_single (0 : Fin N)]
      · rw [hg0, max_eq_left (by linarith)]
      · intro d _ hd
        rw [hg_other d hd, sub_self, max_self]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    rw [hsum]
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    have hmin : min 1 ((B : ℝ) / (N : ℝ)) = 1 :=
      min_eq_left ((one_le_div hN_pos).mpr (le_of_not_ge hBN))
    rw [hmin]
    unfold cvarObj
    have hsum : ∑ d : Fin N, max ((g d) ^ 2 - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hd : d = 0
      · subst hd; rw [hg0, sub_self, max_self]
      · rw [hg_other d hd]
        exact max_eq_right (by linarith)
    rw [hsum]
    linarith

/-- **Theorem 4 (`cvar_localized_sidelobe_bound`)**:
If `g` is supported on `S : Finset (Fin N)` containing `0`, `(g 0)^2 = 1`, `(g d)^2 = η^2`
on `S \ {0}`, and `g d = 0` outside `S`, then `cvarObj g B` achieves all three regime bounds. -/
theorem cvar_localized_sidelobe_bound {N B : ℕ} [NeZero N] (g : Fin N → ℝ)
    (S : Finset (Fin N)) (h0S : (0 : Fin N) ∈ S) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hg0 : (g 0) ^ 2 = 1)
    (hgS : ∀ d ∈ S, d ≠ 0 → (g d) ^ 2 = η ^ 2)
    (hgOut : ∀ d : Fin N, d ∉ S → (g d) ^ 2 = 0) :
    cvarObj g B 0 = ((B : ℝ) / (N : ℝ)) * (1 + ((S.card : ℝ) - 1) * η ^ 2) ∧
    cvarObj g B (η ^ 2) = η ^ 2 + (1 - η ^ 2) * ((B : ℝ) / (N : ℝ)) ∧
    cvarObj g B 1 = 1 := by
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold cvarObj
    have hsum : ∑ d : Fin N, max ((g d) ^ 2 - 0) 0 = 1 + ((S.card : ℝ) - 1) * η ^ 2 := by
      have hsub : ∑ d : Fin N, max ((g d) ^ 2 - 0) 0 = ∑ d ∈ S, (g d) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun d _ => ?_
          rw [sub_zero, max_eq_left (sq_nonneg _)]
        · intro d _ hdS
          rw [hgOut d hdS, sub_zero, max_self]
      rw [hsub, ← Finset.add_sum_erase S (fun d => (g d) ^ 2) h0S, hg0]
      have herase : ∑ d ∈ S.erase 0, (g d) ^ 2 = ((S.card : ℝ) - 1) * η ^ 2 := by
        have hconst : ∑ d ∈ S.erase 0, (g d) ^ 2 = ∑ _d ∈ S.erase 0, η ^ 2 :=
          Finset.sum_congr rfl fun d hd => hgS d (Finset.mem_of_mem_erase hd)
            (Finset.ne_of_mem_erase hd)
        rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0S,
          Nat.cast_sub hSpos, Nat.cast_one]
      rw [herase]
    rw [hsum, zero_add]
  · unfold cvarObj
    have hsum : ∑ d : Fin N, max ((g d) ^ 2 - η ^ 2) 0 = 1 - η ^ 2 := by
      rw [Finset.sum_eq_single (0 : Fin N)]
      · rw [hg0, max_eq_left (by linarith)]
      · intro d _ hd
        by_cases hdS : d ∈ S
        · rw [hgS d hdS hd, sub_self, max_self]
        · rw [hgOut d hdS]
          exact max_eq_right (by linarith [sq_nonneg η])
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    rw [hsum]
    ring
  · unfold cvarObj
    have hsum : ∑ d : Fin N, max ((g d) ^ 2 - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hd : d = 0
      · subst hd; rw [hg0, sub_self, max_self]
      · by_cases hdS : d ∈ S
        · rw [hgS d hdS hd]
          exact max_eq_right (by linarith)
        · rw [hgOut d hdS]
          norm_num
    rw [hsum]
    ring

/-- **Theorem 5 (`support_hit_count_bound`)**:
For any heavy-lobe set `S : Finset (Fin N)`, encoder `c : Fin N → Fin B`, and ghost query
paths `path : Fin B → Fin K → Fin N`, the number of locations `a : Fin N` hit by `S` along
their ghost path is at most `min N (B * K * S.card)`. -/
theorem support_hit_count_bound {N B K : ℕ} [NeZero N]
    (S : Finset (Fin N)) (c : Fin N → Fin B) (path : Fin B → Fin K → Fin N) :
    (Finset.univ.filter (fun a : Fin N => ∃ t : Fin K, path (c a) t - a ∈ S)).card ≤
      min N (B * K * S.card) := by
  classical
  refine le_min ?_ ?_
  · calc (Finset.univ.filter (fun a : Fin N => ∃ t : Fin K, path (c a) t - a ∈ S)).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := Fintype.card_fin N
  · let cover : Finset (Fin N) :=
      Finset.univ.biUnion fun j : Fin B =>
        Finset.univ.biUnion fun t : Fin K =>
          S.image fun d : Fin N => path j t - d
    have hsub :
        Finset.univ.filter (fun a : Fin N => ∃ t : Fin K, path (c a) t - a ∈ S) ⊆ cover := by
      intro a ha
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp ha).2
      simp only [cover, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨c a, t, path (c a) t - a, ht, ?_⟩
      abel
    calc (Finset.univ.filter (fun a : Fin N => ∃ t : Fin K, path (c a) t - a ∈ S)).card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin B, (Finset.univ.biUnion fun t : Fin K =>
            S.image fun d : Fin N => path j t - d).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin B, ∑ t : Fin K, (S.image fun d : Fin N => path j t - d).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin B, ∑ _t : Fin K, S.card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = B * K * S.card := by
            simp [Finset.sum_const, mul_assoc]

/-- **Theorem 6 (`k_min_cvar_lower`)**:
From Theorem 1's pure-tail inequality at `ε ≤ 1/4` and `b ≤ M / 32`, the required number of
raw reads satisfies `ν^2 / (16 * Q) ≤ K`. -/
theorem k_min_cvar_lower {ε b M K Q ν : ℝ}
    (hε : ε ≤ 1 / 4) (hM : 0 < M) (hbM : b ≤ M / 32)
    (hQ : 0 < Q) (hν : 0 < ν) (hK : 0 ≤ K)
    (hbound : 1 / 2 ≤ ε + Real.sqrt (K * Q / (4 * ν ^ 2)) + Real.sqrt (b * Real.log 2 / (2 * M))) :
    ν ^ 2 / (16 * Q) ≤ K := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hinfo_le : b * Real.log 2 / (2 * M) ≤ 1 / 64 := by
    have h1 : b * Real.log 2 ≤ (M / 32) * 1 := by
      have hm1 : b * Real.log 2 ≤ (M / 32) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hbM hlog2_nn
      have hm2 : (M / 32) * Real.log 2 ≤ (M / 32) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsqrt_info : Real.sqrt (b * Real.log 2 / (2 * M)) ≤ 1 / 8 := by
    calc Real.sqrt (b * Real.log 2 / (2 * M)) ≤ Real.sqrt (1 / 64) := Real.sqrt_le_sqrt hinfo_le
      _ = 1 / 8 := by
          rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_K : (1 / 8 : ℝ) ≤ Real.sqrt (K * Q / (4 * ν ^ 2)) := by linarith
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ K * Q / (4 * ν ^ 2) := by
    have hle := mul_self_le_mul_self (by norm_num) hsqrt_K
    rw [← sq, ← sq, Real.sq_sqrt (by positivity)] at hle
    exact hle
  have hmul : (1 / 64 : ℝ) * (4 * ν ^ 2) ≤ K * Q :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ν ^ 2)).mp
      (by linarith : 1 / 64 ≤ K * Q / (4 * ν ^ 2))
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Binary relative entropy `d(a ‖ b)` in nats for `a, b ∈ (0, 1)`. -/
noncomputable def binKL (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

private lemma binKL_nonneg {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ binKL a b := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos h1b h1a)
  have hlog1 : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb0.ne' ha0.ne', Real.log_div ha0.ne' hb0.ne']
    ring
  have hlog2 : Real.log ((1 - b) / (1 - a)) = -Real.log ((1 - a) / (1 - b)) := by
    rw [Real.log_div h1b.ne' h1a.ne', Real.log_div h1a.ne' h1b.ne']
    ring
  rw [hlog1] at h1
  rw [hlog2] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 ha0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 h1a.le
  have hcancel : a * (b / a - 1) + (1 - a) * ((1 - b) / (1 - a) - 1) = 0 := by
    field_simp [ha0.ne', h1a.ne']
    ring
  unfold binKL
  linarith

private lemma binKL_pos_of_ne {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hne : a ≠ b) : 0 < binKL a b := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hne1 : b / a ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq ha0.ne').mp h).symm
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hb0 ha0) hne1
  have h2 := Real.log_le_sub_one_of_pos (div_pos h1b h1a)
  have hlog1 : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb0.ne' ha0.ne', Real.log_div ha0.ne' hb0.ne']
    ring
  have hlog2 : Real.log ((1 - b) / (1 - a)) = -Real.log ((1 - a) / (1 - b)) := by
    rw [Real.log_div h1b.ne' h1a.ne', Real.log_div h1a.ne' h1b.ne']
    ring
  rw [hlog1] at h1
  rw [hlog2] at h2
  have hm1 := mul_lt_mul_of_pos_left h1 ha0
  have hm2 := mul_le_mul_of_nonneg_left h2 h1a.le
  have hcancel : a * (b / a - 1) + (1 - a) * ((1 - b) / (1 - a) - 1) = 0 := by
    field_simp [ha0.ne', h1a.ne']
    ring
  unfold binKL
  linarith

/-- **Theorem 7 (`charge_one_tv_hybrid`)**:
Exact single-TV hybrid exchange algebra (NO factor-of-2 TV doubling) and event-specific
binary relative entropy monotonicity (Theorem 1A(1)–(2)):
1. From `p0E ≤ p0H + p0F`, identical restricted event probability `pLoF = pActF ≤ ε`,
   and single-TV coupling `p0F - pLoF ≤ tv`: `p0E ≤ ε + p0H + tv`.
2. For any `0 < b₁ ≤ b₂ ≤ a₁ ≤ a₂ < 1`, `binKL a₁ b₂ ≤ binKL a₂ b₁`, so setting
   `a₁ = e - h₀ ≤ P₀(F) = a₂` and `b₁ = P_lo(F) ≤ ε = b₂` yields
   `d(e - h₀ ‖ ε) ≤ d(P₀(F) ‖ P_lo(F))`. -/
theorem charge_one_tv_hybrid :
    (∀ p0E p0H p0F pLoF pActF ε tv : ℝ,
      p0E ≤ p0H + p0F → pLoF = pActF → pActF ≤ ε → p0F - pLoF ≤ tv →
      p0E ≤ ε + p0H + tv) ∧
    (∀ a1 a2 b1 b2 : ℝ,
      0 < b1 → b1 ≤ b2 → b2 ≤ a1 → a1 ≤ a2 → a2 < 1 →
      binKL a1 b2 ≤ binKL a2 b1) := by
  refine ⟨?_, ?_⟩
  · intro p0E p0H p0F pLoF pActF ε tv h1 h2 h3 h4
    linarith
  · intro a1 a2 b1 b2 hb1 hb12 hb2a1 ha12 ha21
    have hb2 : 0 < b2 := lt_of_lt_of_le hb1 hb12
    have ha1 : 0 < a1 := lt_of_lt_of_le hb2 hb2a1
    have ha2 : 0 < a2 := lt_of_lt_of_le ha1 ha12
    have h1a2 : 0 < 1 - a2 := by linarith
    have h1a1 : 0 < 1 - a1 := by linarith
    have h1b2 : 0 < 1 - b2 := by linarith
    have h1b1 : 0 < 1 - b1 := by linarith
    -- Step 1: binKL a1 b2 ≤ binKL a1 b1 (decreasing in second argument on (0, a1])
    have hstep1 : binKL a1 b2 ≤ binKL a1 b1 := by
      have hdiff : binKL a1 b1 - binKL a1 b2 =
          a1 * Real.log (b2 / b1) + (1 - a1) * Real.log ((1 - b2) / (1 - b1)) := by
        unfold binKL
        rw [Real.log_div ha1.ne' hb1.ne', Real.log_div h1a1.ne' h1b1.ne',
          Real.log_div ha1.ne' hb2.ne', Real.log_div h1a1.ne' h1b2.ne',
          Real.log_div hb2.ne' hb1.ne', Real.log_div h1b2.ne' h1b1.ne']
        ring
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb1 hb2)
      have h2 := Real.log_le_sub_one_of_pos (div_pos h1b1 h1b2)
      have hl1 : Real.log (b1 / b2) = -Real.log (b2 / b1) := by
        rw [Real.log_div hb1.ne' hb2.ne', Real.log_div hb2.ne' hb1.ne']
        ring
      have hl2 : Real.log ((1 - b1) / (1 - b2)) = -Real.log ((1 - b2) / (1 - b1)) := by
        rw [Real.log_div h1b1.ne' h1b2.ne', Real.log_div h1b2.ne' h1b1.ne']
        ring
      rw [hl1] at h1
      rw [hl2] at h2
      have hm1 := mul_le_mul_of_nonneg_left (by linarith : 1 - b1 / b2 ≤ Real.log (b2 / b1)) ha1.le
      have hm2 := mul_le_mul_of_nonneg_left
        (by linarith : 1 - (1 - b1) / (1 - b2) ≤ Real.log ((1 - b2) / (1 - b1))) h1a1.le
      have halg : a1 * (1 - b1 / b2) + (1 - a1) * (1 - (1 - b1) / (1 - b2)) =
          (b2 - b1) * (a1 - b2) / (b2 * (1 - b2)) := by
        field_simp [hb2.ne', h1b2.ne']
        ring
      have hnn : 0 ≤ (b2 - b1) * (a1 - b2) / (b2 * (1 - b2)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hb2 h1b2).le
      linarith
    -- Step 2: binKL a1 b1 ≤ binKL a2 b1 (increasing in first argument on [b1, 1))
    have hstep2 : binKL a1 b1 ≤ binKL a2 b1 := by
      have hdiff : binKL a2 b1 - binKL a1 b1 =
          (a2 - a1) * Real.log (a1 * (1 - b1) / (b1 * (1 - a1))) + binKL a2 a1 := by
        unfold binKL
        rw [Real.log_div ha2.ne' hb1.ne', Real.log_div h1a2.ne' h1b1.ne',
          Real.log_div ha1.ne' hb1.ne', Real.log_div h1a1.ne' h1b1.ne',
          Real.log_div ha2.ne' ha1.ne', Real.log_div h1a2.ne' h1a1.ne',
          Real.log_div (mul_pos ha1 h1b1).ne' (mul_pos hb1 h1a1).ne',
          Real.log_mul ha1.ne' h1b1.ne', Real.log_mul hb1.ne' h1a1.ne']
        ring
      have hrat : 1 ≤ a1 * (1 - b1) / (b1 * (1 - a1)) := by
        rw [one_le_div (mul_pos hb1 h1a1)]
        nlinarith
      have hlog_nn : 0 ≤ Real.log (a1 * (1 - b1) / (b1 * (1 - a1))) := Real.log_nonneg hrat
      have hkl_nn : 0 ≤ binKL a2 a1 := binKL_nonneg ha2 ha21 ha1 (by linarith)
      have hprod_nn : 0 ≤ (a2 - a1) * Real.log (a1 * (1 - b1) / (b1 * (1 - a1))) :=
        mul_nonneg (by linarith) hlog_nn
      linarith
    linarith

/-- **Theorem 8 (`gaussian_chi2_dv_multiplier`)**:
Exact Laurent–Massart / $\chi^2_1$ Donsker–Varadhan multiplier for Gaussian selection bias:
1. For all `0 ≤ λ < 1/2`: `-½ ln(1 - 2λ) - λ ≤ λ² / (1 - 2λ)`.
2. For all `t > 0` and `0 < λ < 1/2`:
   `(1/λ) * (t - ½ ln(1 - 2λ)) ≤ 1 + t/λ + λ/(1 - 2λ)` and
   `1 + 2√t + 2t ≤ 1 + t/λ + λ/(1 - 2λ)`.
3. For all `t > 0`, `λ* = √t / (1 + 2√t) ∈ (0, 1/2)` attains `1 + 2√t + 2t` identically,
   yielding `(1/λ*) * (t - ½ ln(1 - 2λ*)) ≤ 1 + 2√t + 2t`. -/
theorem gaussian_chi2_dv_multiplier :
    (∀ l : ℝ, 0 ≤ l → l < 1 / 2 →
      -(1 / 2 : ℝ) * Real.log (1 - 2 * l) - l ≤ l ^ 2 / (1 - 2 * l)) ∧
    (∀ t l : ℝ, 0 < t → 0 < l → l < 1 / 2 →
      (1 / l) * (t - (1 / 2 : ℝ) * Real.log (1 - 2 * l)) ≤ 1 + t / l + l / (1 - 2 * l) ∧
      1 + 2 * Real.sqrt t + 2 * t ≤ 1 + t / l + l / (1 - 2 * l)) ∧
    (∀ t : ℝ, 0 < t →
      let lStar := Real.sqrt t / (1 + 2 * Real.sqrt t)
      0 < lStar ∧ lStar < 1 / 2 ∧
      1 + t / lStar + lStar / (1 - 2 * lStar) = 1 + 2 * Real.sqrt t + 2 * t ∧
      (1 / lStar) * (t - (1 / 2 : ℝ) * Real.log (1 - 2 * lStar)) ≤
        1 + 2 * Real.sqrt t + 2 * t) := by
  have hlog_bd : ∀ l : ℝ, 0 ≤ l → l < 1 / 2 →
      -(1 / 2 : ℝ) * Real.log (1 - 2 * l) - l ≤ l ^ 2 / (1 - 2 * l) := by
    intro l hl0 hl1
    let f : ℝ → ℝ := fun x => x ^ 2 / (1 - 2 * x) + x + (1 / 2 : ℝ) * Real.log (1 - 2 * x)
    have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) l,
        HasDerivAt f (2 * x ^ 2 / (1 - 2 * x) ^ 2) x := by
      intro x hx
      have h12x : 0 < 1 - 2 * x := by linarith [hx.2]
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have h2u : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) x := by
        simpa using h2u.const_sub (1 : ℝ)
      have hdiv := hsq.div hden h12x.ne'
      have hlog := (hden.log h12x.ne').const_mul (1 / 2 : ℝ)
      have htot := (hdiv.add (hasDerivAt_id x)).add hlog
      have hval : (2 * x * (1 - 2 * x) - x ^ 2 * (-2)) / (1 - 2 * x) ^ 2 + 1 +
          (1 / 2 : ℝ) * (-2 / (1 - 2 * x)) = 2 * x ^ 2 / (1 - 2 * x) ^ 2 := by
        field_simp [h12x.ne']
        ring
      rw [hval] at htot
      exact htot
    have hcont : ContinuousOn f (Set.Icc 0 l) := fun x hx =>
      (hf_deriv x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 l)) := fun x hx =>
      (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    have hnonneg : ∀ x ∈ interior (Set.Icc 0 l), 0 ≤ deriv f x := by
      intro x hx
      rw [(hf_deriv x (interior_subset hx)).deriv]
      positivity
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 l) hcont hdiff hnonneg
    have hle := hmono (Set.left_mem_Icc.mpr hl0) (Set.right_mem_Icc.mpr hl0) hl0
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hle
    dsimp [f] at hle
    linarith
  refine ⟨hlog_bd, ?_, ?_⟩
  · intro t l ht hl0 hl1
    have h12l : 0 < 1 - 2 * l := by linarith
    refine ⟨?_, ?_⟩
    · have h1 := hlog_bd l hl0.le hl1
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : t - (1 / 2 : ℝ) * Real.log (1 - 2 * l) ≤ t + l + l ^ 2 / (1 - 2 * l))
        (by positivity : (0 : ℝ) ≤ 1 / l)
      have hrew : (1 / l) * (t + l + l ^ 2 / (1 - 2 * l)) = 1 + t / l + l / (1 - 2 * l) := by
        field_simp [hl0.ne', h12l.ne']
        ring
      linarith
    · have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hdiff : (1 + t / l + l / (1 - 2 * l)) - (1 + 2 * Real.sqrt t + 2 * t) =
          (Real.sqrt t * (1 - 2 * l) - l) ^ 2 / (l * (1 - 2 * l)) := by
        set s := Real.sqrt t
        have h12l' : 1 - l * 2 ≠ 0 := by linarith
        rw [← hst]
        field_simp [hl0.ne', h12l.ne', h12l']
        ring
      have hnn : 0 ≤ (Real.sqrt t * (1 - 2 * l) - l) ^ 2 / (l * (1 - 2 * l)) := by positivity
      linarith
  · intro t ht lStar
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hden : 0 < 1 + 2 * Real.sqrt t := by linarith
    have hl0 : 0 < lStar := div_pos hs hden
    have hl1 : lStar < 1 / 2 := by
      dsimp [lStar]
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h12l : 1 - 2 * lStar = 1 / (1 + 2 * Real.sqrt t) := by
      dsimp [lStar]
      field_simp [hden.ne']
      ring
    have heq : 1 + t / lStar + lStar / (1 - 2 * lStar) = 1 + 2 * Real.sqrt t + 2 * t := by
      rw [h12l]
      dsimp [lStar]
      field_simp [hs.ne', hden.ne']
      nlinarith [hst]
    have hbd := hlog_bd lStar hl0.le hl1
    have h12l_pos : 0 < 1 - 2 * lStar := by linarith
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : t - (1 / 2 : ℝ) * Real.log (1 - 2 * lStar) ≤
        t + lStar + lStar ^ 2 / (1 - 2 * lStar))
      (by positivity : (0 : ℝ) ≤ 1 / lStar)
    have hrew : (1 / lStar) * (t + lStar + lStar ^ 2 / (1 - 2 * lStar)) =
        1 + t / lStar + lStar / (1 - 2 * lStar) := by
      field_simp [hl0.ne', h12l_pos.ne']
      ring
    refine ⟨hl0, hl1, heq, ?_⟩
    linarith

/-- **Theorem 9 (`multi_active_markov_survival`)**:
Multi-active stride-`W` successive halving survival bound (Theorem 2(1)):
1. *Combinatorial elimination event*: If `topSet ⊆ Fin n` retains `m = (n + 1)/2` candidates
   and eliminates ALL elements of a nonempty active set `A` (`Disjoint topSet A`), and every
   kept candidate has score `≥ score a*` for some `a* ∈ A`, then either `score a* < θ` OR
   at least `(n + 1)/2` inactive candidates (`i ∉ A`) have score `≥ θ`.
2. *Exact `3 p_l` Markov union bound*: For every `n ≥ 1`, `1 ≤ k_act ≤ n`, `0 ≤ p_l`,
   `p_l + ((n - k_act : ℝ) * p_l) / (((n + 1) / 2 : ℕ) : ℝ) ≤ 3 * p_l`. -/
theorem multi_active_markov_survival :
    (∀ {n : ℕ} (score : Fin n → ℝ) (A topSet : Finset (Fin n)) (θ : ℝ) (aStar : Fin n),
      aStar ∈ A → Disjoint topSet A → (n + 1) / 2 ≤ topSet.card →
      (∀ i ∈ topSet, score aStar ≤ score i) →
      score aStar < θ ∨
        (n + 1) / 2 ≤ (Finset.univ.filter (fun i : Fin n => i ∉ A ∧ θ ≤ score i)).card) ∧
    (∀ (n k_act : ℕ) (p_l : ℝ),
      1 ≤ n → 1 ≤ k_act → k_act ≤ n → 0 ≤ p_l →
      p_l + ((n - k_act : ℕ) : ℝ) * p_l / (((n + 1) / 2 : ℕ) : ℝ) ≤ 3 * p_l) := by
  classical
  refine ⟨?_, ?_⟩
  · intro n score A topSet θ aStar _ hdisj hcard hbeat
    by_cases hlt : score aStar < θ
    · exact Or.inl hlt
    · right
      have hge : θ ≤ score aStar := le_of_not_gt hlt
      have hsub : topSet ⊆ Finset.univ.filter (fun i : Fin n => i ∉ A ∧ θ ≤ score i) := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, Finset.disjoint_left.mp hdisj hi, le_trans hge (hbeat i hi)⟩
      exact le_trans hcard (Finset.card_le_card hsub)
  · intro n k_act p_l hn hk1 hkn hp
    have hm_pos_nat : 0 < (n + 1) / 2 := by omega
    have hm_pos : (0 : ℝ) < (((n + 1) / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have hnat : n - k_act ≤ 2 * ((n + 1) / 2) := by omega
    have hreal : ((n - k_act : ℕ) : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hdiv : ((n - k_act : ℕ) : ℝ) / (((n + 1) / 2 : ℕ) : ℝ) ≤ 2 :=
      (div_le_iff₀ hm_pos).mpr hreal
    have hmul : ((n - k_act : ℕ) : ℝ) * p_l / (((n + 1) / 2 : ℕ) : ℝ) ≤ 2 * p_l := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hdiv hp
    linarith

/-- **Theorem 10 (`full_circle_alternating_kl_lower`)**:
Exact full-circle (`W = N`) alternating-sidelobe KL averaging identity and matching
`Ω(ν² W / (1 - η)²)` lower bound (Theorem 2(2b)):
1. For any full-circle kernel pair `(g_act, g_null)` on `Fin W` agreeing everywhere except
   `d = 0` where `g_act 0 - g_null 0 = 1 - η`, the uniform shift average of single-step
   Gaussian KL `(g_act (a_t - a) - g_null (a_t - a))^2 / (2 ν^2)` is identically
   `(1 - η)^2 / (2 ν^2 W)`.
2. From Pinsker's inequality `Δ ≤ √(D / 2)` and `D ≤ K (1 - η)^2 / (2 ν^2 W)`:
   `4 ν^2 W Δ^2 / (1 - η)^2 ≤ K` (and a fortiori `2 ν^2 W Δ^2 / (1 - η)^2 ≤ K`). -/
theorem full_circle_alternating_kl_lower :
    (∀ {W : ℕ} [NeZero W] (g_act g_null : Fin W → ℝ) (η ν : ℝ) (a_t : Fin W),
      g_act 0 - g_null 0 = 1 - η →
      (∀ d : Fin W, d ≠ 0 → g_act d = g_null d) →
      (1 / (W : ℝ)) * ∑ a : Fin W, (g_act (a_t - a) - g_null (a_t - a)) ^ 2 / (2 * ν ^ 2) =
        (1 - η) ^ 2 / (2 * ν ^ 2 * (W : ℝ))) ∧
    (∀ K D W ν η Δ : ℝ,
      0 < W → 0 < ν → η < 1 → 0 ≤ Δ → 0 ≤ D →
      Δ ≤ Real.sqrt (D / 2) → D ≤ K * (1 - η) ^ 2 / (2 * ν ^ 2 * W) →
      4 * ν ^ 2 * W * Δ ^ 2 / (1 - η) ^ 2 ≤ K ∧
      2 * ν ^ 2 * W * Δ ^ 2 / (1 - η) ^ 2 ≤ K) := by
  refine ⟨?_, ?_⟩
  · intro W _ g_act g_null η ν a_t h0 hother
    have hshift :
        ∑ a : Fin W, (g_act (a_t - a) - g_null (a_t - a)) ^ 2 / (2 * ν ^ 2) =
          ∑ d : Fin W, (g_act d - g_null d) ^ 2 / (2 * ν ^ 2) :=
      Equiv.sum_comp (Equiv.subLeft a_t) (fun d => (g_act d - g_null d) ^ 2 / (2 * ν ^ 2))
    rw [hshift, Finset.sum_eq_single (0 : Fin W)]
    · rw [h0]
      ring
    · intro d _ hd
      rw [hother d hd, sub_self, zero_pow (by norm_num), zero_div]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ 0))
  · intro K D W ν η Δ hW hν hη hΔ hD hpinsk hkl
    have h1η : 0 < 1 - η := by linarith
    have hsq : Δ ^ 2 ≤ D / 2 := by
      have h := mul_self_le_mul_self hΔ hpinsk
      rw [← sq, ← sq, Real.sq_sqrt (by positivity)] at h
      exact h
    have h4 : 4 * ν ^ 2 * W * Δ ^ 2 ≤ K * (1 - η) ^ 2 := by
      have h2D : 2 * Δ ^ 2 ≤ K * (1 - η) ^ 2 / (2 * ν ^ 2 * W) := by linarith
      have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ν ^ 2 * W)).mp h2D
      linarith
    have htight : 4 * ν ^ 2 * W * Δ ^ 2 / (1 - η) ^ 2 ≤ K :=
      (div_le_iff₀ (sq_pos_of_pos h1η)).mpr h4
    have hpos_term : 0 ≤ 2 * ν ^ 2 * W * Δ ^ 2 / (1 - η) ^ 2 := by positivity
    have h2x : 4 * ν ^ 2 * W * Δ ^ 2 / (1 - η) ^ 2 =
        2 * (2 * ν ^ 2 * W * Δ ^ 2 / (1 - η) ^ 2) := by ring
    refine ⟨htight, by linarith⟩

/-! ## Section 2: Gaussian Water-Filling, Complete 3-Region Phase Diagram & Binary Hierarchy -/

/-- Hybrid Gaussian content MSE under transient/persistent split `(b_t, b_p)`. -/
noncomputable def gaussHybridMSE (α M ρ b_t b_p : ℝ) : ℝ :=
  (1 - α) * (2 : ℝ) ^ (-(2 * b_t / ((1 - α) * M))) +
    α * (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * b_p / (α * M)))

/-- Critical transient-priority bit threshold `b_crit = ((1-α)*M/2) * log₂(1/(1-ρ^2))`. -/
noncomputable def bCritGauss (α M ρ : ℝ) : ℝ :=
  ((1 - α) * M / 2) * (Real.log (1 / (1 - ρ ^ 2)) / Real.log 2)

private lemma two_rpow_eq_exp (x : ℝ) : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Theorem 11 (`gaussian_waterfilling_regime1_opt`)**:
In Regime I (`0 ≤ b_cont ≤ bCritGauss α M ρ`), allocating 100% of content bits to vanished
transients (`b_t = b_cont, b_p = 0`) globally minimizes `gaussHybridMSE`. -/
theorem gaussian_waterfilling_regime1_opt {α M ρ b_cont b_t b_p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 < M)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbp : 0 ≤ b_p) (hsum : b_t + b_p = b_cont)
    (hreg1 : b_cont ≤ bCritGauss α M ρ) :
    gaussHybridMSE α M ρ b_cont 0 ≤ gaussHybridMSE α M ρ b_t b_p := by
  have h1α : 0 < 1 - α := by linarith
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbt_eq : b_t = b_cont - b_p := by linarith
  have hthresh : 1 - ρ ^ 2 ≤ (2 : ℝ) ^ (-(2 * b_cont / ((1 - α) * M))) := by
    rw [two_rpow_eq_exp]
    have harg : Real.log (1 - ρ ^ 2) ≤ Real.log 2 * -(2 * b_cont / ((1 - α) * M)) := by
      unfold bCritGauss at hreg1
      rw [one_div, Real.log_inv] at hreg1
      have h1 : 2 * b_cont / ((1 - α) * M) ≤ -Real.log (1 - ρ ^ 2) / Real.log 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hreg1 (by norm_num : (0 : ℝ) ≤ 2)
        have hrew : 2 * (((1 - α) * M / 2) * (-Real.log (1 - ρ ^ 2) / Real.log 2)) =
            (-Real.log (1 - ρ ^ 2) / Real.log 2) * ((1 - α) * M) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hlog2.le
      rw [mul_div_cancel₀ _ hlog2.ne'] at h2
      linarith
    calc 1 - ρ ^ 2 = Real.exp (Real.log (1 - ρ ^ 2)) := (Real.exp_log h1ρ2).symm
      _ ≤ Real.exp (Real.log 2 * -(2 * b_cont / ((1 - α) * M))) := Real.exp_le_exp.mpr harg
  have hterm1 :
      (1 - α) * (2 : ℝ) ^ (-(2 * b_cont / ((1 - α) * M))) *
        (1 + (2 * Real.log 2 / ((1 - α) * M)) * b_p) ≤
      (1 - α) * (2 : ℝ) ^ (-(2 * b_t / ((1 - α) * M))) := by
    rw [hbt_eq, two_rpow_eq_exp, two_rpow_eq_exp]
    have hsplit : Real.log 2 * -(2 * (b_cont - b_p) / ((1 - α) * M)) =
        Real.log 2 * -(2 * b_cont / ((1 - α) * M)) + (2 * Real.log 2 / ((1 - α) * M)) * b_p := by
      field_simp [h1α.ne', hM.ne']
      ring
    rw [hsplit, Real.exp_add]
    have hexp := Real.add_one_le_exp ((2 * Real.log 2 / ((1 - α) * M)) * b_p)
    have hcoeff : 0 ≤ (1 - α) * Real.exp (Real.log 2 * -(2 * b_cont / ((1 - α) * M))) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 1 + (2 * Real.log 2 / ((1 - α) * M)) * b_p ≤
        Real.exp ((2 * Real.log 2 / ((1 - α) * M)) * b_p)) hcoeff
    linarith
  have hterm2 :
      α * (1 - ρ ^ 2) * (1 - (2 * Real.log 2 / (α * M)) * b_p) ≤
      α * (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * b_p / (α * M))) := by
    rw [two_rpow_eq_exp]
    have harg : Real.log 2 * -(2 * b_p / (α * M)) = -((2 * Real.log 2 / (α * M)) * b_p) := by
      field_simp [hα0.ne', hM.ne']
    rw [harg]
    have hexp := Real.add_one_le_exp (-((2 * Real.log 2 / (α * M)) * b_p))
    have hcoeff : 0 ≤ α * (1 - ρ ^ 2) := by positivity
    exact mul_le_mul_of_nonneg_left
      (by linarith : 1 - (2 * Real.log 2 / (α * M)) * b_p ≤
        Real.exp (-((2 * Real.log 2 / (α * M)) * b_p))) hcoeff
  unfold gaussHybridMSE
  have hzero_p : (2 : ℝ) ^ (-(2 * (0 : ℝ) / (α * M))) = 1 := by simp
  rw [hzero_p, mul_one]
  have hslope :
      ((1 - α) * (2 : ℝ) ^ (-(2 * b_cont / ((1 - α) * M))) *
          ((2 * Real.log 2 / ((1 - α) * M)) * b_p)) -
        (α * (1 - ρ ^ 2) * ((2 * Real.log 2 / (α * M)) * b_p)) =
      (2 * Real.log 2 / M) * b_p *
        ((2 : ℝ) ^ (-(2 * b_cont / ((1 - α) * M))) - (1 - ρ ^ 2)) := by
    field_simp [h1α.ne', hα0.ne', hM.ne']
  have hslope_nn : 0 ≤ (2 * Real.log 2 / M) * b_p *
      ((2 : ℝ) ^ (-(2 * b_cont / ((1 - α) * M))) - (1 - ρ ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- **Theorem 12 (`gaussian_waterfilling_regime2_opt`)**:
Universal Regime II lower bound and exact attainment `(1 - ρ^2)^α * 2^(-2 b_cont / M)`. -/
theorem gaussian_waterfilling_regime2_opt {α M ρ b_cont : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ b_t b_p : ℝ, b_t + b_p = b_cont →
      (1 - ρ ^ 2) ^ α * (2 : ℝ) ^ (-(2 * b_cont / M)) ≤ gaussHybridMSE α M ρ b_t b_p) ∧
    gaussHybridMSE α M ρ
      ((1 - α) * b_cont + α * bCritGauss α M ρ)
      (α * (b_cont - bCritGauss α M ρ)) =
      (1 - ρ ^ 2) ^ α * (2 : ℝ) ^ (-(2 * b_cont / M)) := by
  have h1α : 0 < 1 - α := by linarith
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · intro b_t b_p hsum
    let x : ℝ := (2 : ℝ) ^ (-(2 * b_t / ((1 - α) * M)))
    let y : ℝ := (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * b_p / (α * M)))
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < y := by dsimp [y]; positivity
    let G : ℝ := x ^ (1 - α) * y ^ α
    have hG : 0 < G := mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    have ham : G ≤ (1 - α) * x + α * y := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx hG)
      have h2 := Real.log_le_sub_one_of_pos (div_pos hy hG)
      have hlogG : Real.log G = (1 - α) * Real.log x + α * Real.log y := by
        dsimp [G]
        rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
          Real.log_rpow hx, Real.log_rpow hy]
      have hcomb : (1 - α) * Real.log (x / G) + α * Real.log (y / G) = 0 := by
        rw [Real.log_div hx.ne' hG.ne', Real.log_div hy.ne' hG.ne', hlogG]
        ring
      have hineq : 0 ≤ (1 - α) * (x / G - 1) + α * (y / G - 1) := by
        have hm1 := mul_le_mul_of_nonneg_left h1 h1α.le
        have hm2 := mul_le_mul_of_nonneg_left h2 hα0.le
        linarith
      have hrew : (1 - α) * (x / G - 1) + α * (y / G - 1) = ((1 - α) * x + α * y) / G - 1 := by
        field_simp [hG.ne']
        ring
      rw [hrew] at hineq
      exact (one_le_div hG).mp (by linarith)
    have hG_eq : G = (1 - ρ ^ 2) ^ α * (2 : ℝ) ^ (-(2 * b_cont / M)) := by
      have hpos_rhs : 0 < (1 - ρ ^ 2) ^ α * (2 : ℝ) ^ (-(2 * b_cont / M)) := by positivity
      rw [← Real.exp_log hG, ← Real.exp_log hpos_rhs]
      congr 1
      dsimp [G, x, y]
      rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
        Real.log_rpow hx, Real.log_rpow hy,
        Real.log_mul h1ρ2.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.log_mul (Real.rpow_pos_of_pos h1ρ2 _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow h1ρ2, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      rw [← hsum]
      field_simp [h1α.ne', hα0.ne', hM.ne']
      ring
    rw [hG_eq] at ham
    unfold gaussHybridMSE
    dsimp [x, y] at ham
    linarith
  · unfold gaussHybridMSE bCritGauss
    set V := (1 - ρ ^ 2) ^ α * (2 : ℝ) ^ (-(2 * b_cont / M))
    have hV : 0 < V := by dsimp [V]; positivity
    have hterm1 : (2 : ℝ) ^ (-(2 * ((1 - α) * b_cont +
        α * ((1 - α) * M / 2 * (Real.log (1 / (1 - ρ ^ 2)) / Real.log 2))) / ((1 - α) * M))) = V := by
      have hpos_l : 0 < (2 : ℝ) ^ (-(2 * ((1 - α) * b_cont +
          α * ((1 - α) * M / 2 * (Real.log (1 / (1 - ρ ^ 2)) / Real.log 2))) / ((1 - α) * M))) := by
        positivity
      rw [← Real.exp_log hpos_l, ← Real.exp_log hV]
      congr 1
      dsimp [V]
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.log_mul (Real.rpow_pos_of_pos h1ρ2 _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow h1ρ2, Real.log_rpow (by norm_num : (0 : ℝ) < 2), one_div, Real.log_inv]
      field_simp [h1α.ne', hM.ne', hlog2.ne']
      ring
    have hterm2 : (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * (α * (b_cont -
        (1 - α) * M / 2 * (Real.log (1 / (1 - ρ ^ 2)) / Real.log 2))) / (α * M))) = V := by
      have hpos_l : 0 < (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * (α * (b_cont -
          (1 - α) * M / 2 * (Real.log (1 / (1 - ρ ^ 2)) / Real.log 2))) / (α * M))) := by
        positivity
      rw [← Real.exp_log hpos_l, ← Real.exp_log hV]
      congr 1
      dsimp [V]
      rw [Real.log_mul h1ρ2.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.log_mul (Real.rpow_pos_of_pos h1ρ2 _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow h1ρ2, Real.log_rpow (by norm_num : (0 : ℝ) < 2), one_div, Real.log_inv]
      field_simp [hα0.ne', hM.ne', hlog2.ne']
      ring
    rw [hterm1, mul_assoc, hterm2]
    ring

/-- **Theorem 13 (`phase_boundary_rho_star_gauss`)**:
Exact Gaussian Regime II phase boundary: hybrid live re-measurement strictly beats pure
archival memory `2^(-2 b / M)` iff `1 - 2^(-2 b_addr / (α M)) < ρ^2`. -/
theorem phase_boundary_rho_star_gauss {α M b b_addr ρ : ℝ}
    (hα : 0 < α) (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (1 - ρ ^ 2) ^ α * (2 : ℝ) ^ (-(2 * (b - b_addr) / M)) < (2 : ℝ) ^ (-(2 * b / M)) ↔
      1 - (2 : ℝ) ^ (-(2 * b_addr / (α * M))) < ρ ^ 2 := by
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlhs_pos : 0 < (1 - ρ ^ 2) ^ α * (2 : ℝ) ^ (-(2 * (b - b_addr) / M)) := by positivity
  have hrhs_pos : 0 < (2 : ℝ) ^ (-(2 * b / M)) := by positivity
  rw [← Real.log_lt_log_iff hlhs_pos hrhs_pos,
    Real.log_mul (Real.rpow_pos_of_pos h1ρ2 _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_rpow h1ρ2, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog_eq :
      α * Real.log (1 - ρ ^ 2) + -(2 * (b - b_addr) / M) * Real.log 2 <
        -(2 * b / M) * Real.log 2 ↔
      Real.log (1 - ρ ^ 2) < -(2 * b_addr / (α * M)) * Real.log 2 := by
    constructor <;> intro h
    · have h1 : α * Real.log (1 - ρ ^ 2) < -(2 * b_addr / M) * Real.log 2 := by
        have hrew : -(2 * (b - b_addr) / M) * Real.log 2 =
            -(2 * b / M) * Real.log 2 + (2 * b_addr / M) * Real.log 2 := by ring
        linarith
      have h2 := (lt_div_iff₀' hα).mpr h1
      have hrew2 : -(2 * b_addr / M) * Real.log 2 / α = -(2 * b_addr / (α * M)) * Real.log 2 := by
        field_simp [hα.ne', hM.ne']
      linarith
    · have h1 : α * Real.log (1 - ρ ^ 2) < -(2 * b_addr / M) * Real.log 2 := by
        have hmul := mul_lt_mul_of_pos_left h hα
        have hrew : α * (-(2 * b_addr / (α * M)) * Real.log 2) =
            -(2 * b_addr / M) * Real.log 2 := by
          field_simp [hα.ne', hM.ne']
        linarith
      have hrew : -(2 * (b - b_addr) / M) * Real.log 2 =
          -(2 * b / M) * Real.log 2 + (2 * b_addr / M) * Real.log 2 := by ring
      linarith
  rw [hlog_eq]
  have hrpow_log : Real.log ((2 : ℝ) ^ (-(2 * b_addr / (α * M)))) =
      -(2 * b_addr / (α * M)) * Real.log 2 := Real.log_rpow (by norm_num) _
  rw [← hrpow_log, Real.log_lt_log_iff h1ρ2 (by positivity)]
  constructor <;> intro h <;> linarith

/-- Optimal hybrid MSE `D_hyb(s)` across Regimes I and II (`s = 1 - ρ_eff^2`). -/
noncomputable def gaussDHyb (α M b c s : ℝ) : ℝ :=
  let t := (2 : ℝ) ^ (-(2 * (b - c) / ((1 - α) * M)))
  if s ≤ t then (1 - α) * t + α * s else s ^ α * (2 : ℝ) ^ (-(2 * (b - c) / M))

/-- Archival extinction threshold `b_min(α, M, c) = c/α - ((1-α)*M/(2α)) * log₂(1/(1-α))`. -/
noncomputable def bMinArch (α M c : ℝ) : ℝ :=
  c / α - ((1 - α) * M / (2 * α)) * (Real.log (1 / (1 - α)) / Real.log 2)

/-- **Theorem 14 (`three_region_phase_diagram_exact`)**:
Exact complete three-region phase diagram (Theorem 4A(2)) comparing `D_hyb(s)` against pure
archival MSE `x = 2^(-2b/M)` for `0 < α < 1`, `M > 0`, `s > 0`:
1. **Region A (`b ≤ b_min`)**: Pure archival strictly dominates (`x < D_hyb(s)`) for ALL `s > 0`.
2. **Region B (`b_min < b < c / α`)**: `D_hyb(s) < x ↔ s < s_*^(I)` where
   `s_*^(I) = (x - (1 - α)*t) / α`, with `0 < s_*^(I) < s_*^(II) = 2^(-2c/(α M))`
   (equivalently `ρ_*^(I) > ρ_*^(II)`).
3. **Region C (`c / α ≤ b`)**: `D_hyb(s) < x ↔ s < s_*^(II) = 2^(-2c/(α M))`.
4. **Exact Continuous Join**: At `b = c / α`, `s_*^(I) = s_*^(II)`. -/
theorem three_region_phase_diagram_exact {α M b c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 < M) :
    let x := (2 : ℝ) ^ (-(2 * b / M))
    let t := (2 : ℝ) ^ (-(2 * (b - c) / ((1 - α) * M)))
    let s1 := (x - (1 - α) * t) / α
    let s2 := (2 : ℝ) ^ (-(2 * c / (α * M)))
    (b ≤ bMinArch α M c → ∀ s : ℝ, 0 < s → x < gaussDHyb α M b c s) ∧
    (bMinArch α M c < b → b < c / α →
      0 < s1 ∧ s1 < s2 ∧ (∀ s : ℝ, 0 < s → (gaussDHyb α M b c s < x ↔ s < s1))) ∧
    (c / α ≤ b → ∀ s : ℝ, 0 < s → (gaussDHyb α M b c s < x ↔ s < s2)) ∧
    (b = c / α → s1 = s2) := by
  intro x t s1 s2
  have h1α : 0 < 1 - α := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hs2_pos : 0 < s2 := by dsimp [s2]; positivity
  -- Exact factorizations: t^(1-α) = 2^(-2(b-c)/M) and x = s2^α * t^(1-α)
  have ht_pow : t ^ (1 - α) = (2 : ℝ) ^ (-(2 * (b - c) / M)) := by
    have hp1 : 0 < t ^ (1 - α) := Real.rpow_pos_of_pos ht_pos _
    have hp2 : 0 < (2 : ℝ) ^ (-(2 * (b - c) / M)) := by positivity
    rw [← Real.exp_log hp1, ← Real.exp_log hp2]
    congr 1
    dsimp [t]
    rw [Real.log_rpow ht_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp [h1α.ne', hM.ne']
  have hx_fact : x = s2 ^ α * t ^ (1 - α) := by
    have hp2 : 0 < s2 ^ α * t ^ (1 - α) :=
      mul_pos (Real.rpow_pos_of_pos hs2_pos _) (Real.rpow_pos_of_pos ht_pos _)
    rw [← Real.exp_log hx_pos, ← Real.exp_log hp2]
    congr 1
    dsimp [x, s2, t]
    rw [Real.log_mul (Real.rpow_pos_of_pos hs2_pos _).ne' (Real.rpow_pos_of_pos ht_pos _).ne',
      Real.log_rpow hs2_pos, Real.log_rpow ht_pos,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp [hα0.ne', h1α.ne', hM.ne']
    ring
  -- Exact log comparison between x and (1 - α) * t
  have hlog_bmin :
      Real.log x - Real.log ((1 - α) * t) =
        (2 * α * Real.log 2 / ((1 - α) * M)) * (b - bMinArch α M c) := by
    dsimp [x, t]
    unfold bMinArch
    rw [Real.log_mul h1α.ne' ht_pos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), one_div, Real.log_inv]
    field_simp [hα0.ne', h1α.ne', hM.ne', hlog2.ne']
    ring
  -- Exact log comparison between x and t
  have hlog_xt :
      Real.log x - Real.log t = (2 * α * Real.log 2 / ((1 - α) * M)) * (b - c / α) := by
    dsimp [x, t]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp [hα0.ne', h1α.ne', hM.ne']
    ring
  have hcoeff_pos : 0 < 2 * α * Real.log 2 / ((1 - α) * M) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Region A: b ≤ bMinArch
    intro hregA s hs
    have hxt : x ≤ (1 - α) * t := by
      rw [← Real.log_le_log_iff hx_pos (mul_pos h1α ht_pos)]
      have hle : Real.log x - Real.log ((1 - α) * t) ≤ 0 := by
        rw [hlog_bmin]
        exact mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le (by linarith)
      linarith
    unfold gaussDHyb
    change x < if s ≤ t then (1 - α) * t + α * s else s ^ α * (2 : ℝ) ^ (-(2 * (b - c) / M))
    split_ifs with hst
    · nlinarith
    · rw [← ht_pow]
      have hst' : t < s := lt_of_not_ge hst
      have hpow : t ^ α < s ^ α := Real.rpow_lt_rpow ht_pos.le hst' hα0
      have hgt : t < s ^ α * t ^ (1 - α) := by
        have hm := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos ht_pos (1 - α))
        have hcomb : t ^ α * t ^ (1 - α) = t := by
          rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
        linarith
      nlinarith
  · -- Region B: bMinArch < b < c / α
    intro hgt_min hlt_ca
    have hx_gt : (1 - α) * t < x := by
      rw [← Real.log_lt_log_iff (mul_pos h1α ht_pos) hx_pos]
      have hpos : 0 < Real.log x - Real.log ((1 - α) * t) := by
        rw [hlog_bmin]
        exact mul_pos hcoeff_pos (by linarith)
      linarith
    have hx_lt_t : x < t := by
      rw [← Real.log_lt_log_iff hx_pos ht_pos]
      have hneg : Real.log x - Real.log t < 0 := by
        rw [hlog_xt]
        exact mul_neg_of_pos_of_neg hcoeff_pos (by linarith)
      linarith
    have hs1_pos : 0 < s1 := div_pos (by linarith) hα0
    have hs1_lt_t : s1 < t := by
      dsimp [s1]
      rw [div_lt_iff₀ hα0]
      linarith
    have hs2_ne_t : s2 ≠ t := by
      intro heq
      rw [heq, ← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one] at hx_fact
      linarith
    -- Strict weighted AM-GM: x = s2^α * t^(1-α) < α*s2 + (1-α)*t
    have ham_strict : x < α * s2 + (1 - α) * t := by
      have hne1 : s2 / x ≠ 1 := by
        intro h
        have hs2x : s2 = x := (div_eq_one_iff_eq hx_pos.ne').mp h
        have htx : t ^ (1 - α) = x ^ (1 - α) := by
          have h1 : x ^ α * x ^ (1 - α) = x := by
            rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
          rw [hs2x] at hx_fact
          exact mul_left_cancel₀ (Real.rpow_pos_of_pos hx_pos α).ne' (by linarith)
        have hteq : t = x := by
          have hl := congrArg Real.log htx
          rw [Real.log_rpow ht_pos, Real.log_rpow hx_pos] at hl
          have hlogeq : Real.log t = Real.log x := mul_left_cancel₀ h1α.ne' hl
          rw [← Real.exp_log ht_pos, ← Real.exp_log hx_pos, hlogeq]
        exact hs2_ne_t (by linarith)
      have h1 := Real.log_lt_sub_one_of_pos (div_pos hs2_pos hx_pos) hne1
      have h2 := Real.log_le_sub_one_of_pos (div_pos ht_pos hx_pos)
      have hlogx : Real.log x = α * Real.log s2 + (1 - α) * Real.log t := by
        conv_lhs => rw [hx_fact]
        rw [Real.log_mul (Real.rpow_pos_of_pos hs2_pos _).ne' (Real.rpow_pos_of_pos ht_pos _).ne',
          Real.log_rpow hs2_pos, Real.log_rpow ht_pos]
      have hcomb : α * Real.log (s2 / x) + (1 - α) * Real.log (t / x) = 0 := by
        rw [Real.log_div hs2_pos.ne' hx_pos.ne', Real.log_div ht_pos.ne' hx_pos.ne', hlogx]
        ring
      have hineq : 0 < α * (s2 / x - 1) + (1 - α) * (t / x - 1) := by
        have hm1 := mul_lt_mul_of_pos_left h1 hα0
        have hm2 := mul_le_mul_of_nonneg_left h2 h1α.le
        linarith
      have hrew : α * (s2 / x - 1) + (1 - α) * (t / x - 1) =
          (α * s2 + (1 - α) * t) / x - 1 := by
        field_simp [hx_pos.ne']
        ring
      rw [hrew] at hineq
      exact (one_lt_div hx_pos).mp (by linarith)
    have hs1_lt_s2 : s1 < s2 := by
      dsimp [s1]
      rw [div_lt_iff₀ hα0]
      linarith
    refine ⟨hs1_pos, hs1_lt_s2, ?_⟩
    intro s hs
    unfold gaussDHyb
    change (if s ≤ t then (1 - α) * t + α * s else s ^ α * (2 : ℝ) ^ (-(2 * (b - c) / M))) < x ↔
      s < s1
    split_ifs with hst
    · dsimp [s1]
      rw [lt_div_iff₀ hα0]
      constructor <;> intro h <;> linarith
    · rw [← ht_pow]
      have hst' : t < s := lt_of_not_ge hst
      have hpow : t ^ α < s ^ α := Real.rpow_lt_rpow ht_pos.le hst' hα0
      have hgt : t < s ^ α * t ^ (1 - α) := by
        have hm := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos ht_pos (1 - α))
        have hcomb : t ^ α * t ^ (1 - α) = t := by
          rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
        linarith
      constructor <;> intro h <;> linarith
  · -- Region C: c / α ≤ b
    intro hregC s hs
    have ht_le_x : t ≤ x := by
      rw [← Real.log_le_log_iff ht_pos hx_pos]
      have hnn : 0 ≤ Real.log x - Real.log t := by
        rw [hlog_xt]
        exact mul_nonneg hcoeff_pos.le (by linarith)
      linarith
    have ht_le_s2 : t ≤ s2 := by
      have h1 : t ^ α * t ^ (1 - α) ≤ s2 ^ α * t ^ (1 - α) := by
        rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one, ← hx_fact]
        exact ht_le_x
      have h2 : t ^ α ≤ s2 ^ α :=
        le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos ht_pos (1 - α))
      rw [← Real.log_le_log_iff ht_pos hs2_pos]
      have h3 := (Real.log_le_log_iff (Real.rpow_pos_of_pos ht_pos α)
        (Real.rpow_pos_of_pos hs2_pos α)).mpr h2
      rw [Real.log_rpow ht_pos, Real.log_rpow hs2_pos] at h3
      exact le_of_mul_le_mul_left h3 hα0
    unfold gaussDHyb
    change (if s ≤ t then (1 - α) * t + α * s else s ^ α * (2 : ℝ) ^ (-(2 * (b - c) / M))) < x ↔
      s < s2
    split_ifs with hst
    · constructor
      · intro hlt
        rcases lt_or_eq_of_le hst with hlt_t | heq_t
        · exact lt_of_lt_of_le hlt_t ht_le_s2
        · subst heq_t
          have ht_lt_x : t < x := by linarith
          have h1 : t ^ α * t ^ (1 - α) < s2 ^ α * t ^ (1 - α) := by
            rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one, ← hx_fact]
            exact ht_lt_x
          have h2 : t ^ α < s2 ^ α :=
            lt_of_mul_lt_mul_right h1 (Real.rpow_pos_of_pos ht_pos (1 - α)).le
          rw [← Real.log_lt_log_iff ht_pos hs2_pos]
          have h3 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos ht_pos α)
            (Real.rpow_pos_of_pos hs2_pos α)).mpr h2
          rw [Real.log_rpow ht_pos, Real.log_rpow hs2_pos] at h3
          exact lt_of_mul_lt_mul_left h3 hα0.le
      · intro hs_lt_s2
        rcases lt_or_eq_of_le hst with hlt_t | heq_t
        · nlinarith
        · subst heq_t
          have hpow : t ^ α < s2 ^ α := Real.rpow_lt_rpow ht_pos.le hs_lt_s2 hα0
          have hm := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos ht_pos (1 - α))
          have hcomb : t ^ α * t ^ (1 - α) = t := by
            rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
          rw [hcomb, ← hx_fact] at hm
          linarith
    · rw [← ht_pow, hx_fact]
      constructor
      · intro hlt
        have hpow : s ^ α < s2 ^ α :=
          lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos ht_pos (1 - α)).le
        rw [← Real.log_lt_log_iff hs hs2_pos]
        have h3 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hs α)
          (Real.rpow_pos_of_pos hs2_pos α)).mpr hpow
        rw [Real.log_rpow hs, Real.log_rpow hs2_pos] at h3
        exact lt_of_mul_lt_mul_left h3 hα0.le
      · intro hs_lt_s2
        have hpow : s ^ α < s2 ^ α := Real.rpow_lt_rpow hs.le hs_lt_s2 hα0
        exact mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos ht_pos (1 - α))
  · -- Exact join at b = c / α
    intro hbc
    have hlog_eq : Real.log x = Real.log t := by
      have h0 : Real.log x - Real.log t = 0 := by rw [hlog_xt, hbc, sub_self, mul_zero]
      linarith
    have hxt_eq : x = t := by
      rw [← Real.exp_log hx_pos, ← Real.exp_log ht_pos, hlog_eq]
    have hs2_eq : s2 = t := by
      have h1 : t ^ α * t ^ (1 - α) = s2 ^ α * t ^ (1 - α) := by
        rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one, ← hx_fact, hxt_eq]
      have h2 : t ^ α = s2 ^ α :=
        mul_right_cancel₀ (Real.rpow_pos_of_pos ht_pos (1 - α)).ne' h1
      have hl := congrArg Real.log h2
      rw [Real.log_rpow ht_pos, Real.log_rpow hs2_pos] at hl
      have hlogeq : Real.log t = Real.log s2 := mul_left_cancel₀ hα0.ne' hl
      rw [← Real.exp_log hs2_pos, ← Real.exp_log ht_pos, hlogeq]
    dsimp [s1]
    rw [hxt_eq, hs2_eq]
    field_simp [hα0.ne']
    ring

/-- **Theorem 15 (`blind_fusion_strictly_worse_than_wz`)**:
Time-agnostic Blind-Fusion MSE strictly exceeds Wyner-Ziv MSE for all `r > 0` and
`0 < ρ < 1`. -/
theorem blind_fusion_strictly_worse_than_wz {r ρ : ℝ}
    (hr : 0 < r) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * r)) <
      (1 - ρ ^ 2) / ((1 - ρ ^ 2) * (2 : ℝ) ^ (2 * r) + ρ ^ 2) := by
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h2r_gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * r) :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < 2 * r)
  have hden : 0 < (1 - ρ ^ 2) * (2 : ℝ) ^ (2 * r) + ρ ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hinv : (2 : ℝ) ^ (-(2 * r)) * (2 : ℝ) ^ (2 * r) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have hmul : (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * r)) * ((1 - ρ ^ 2) * (2 : ℝ) ^ (2 * r) + ρ ^ 2) =
      (1 - ρ ^ 2) * ((1 - ρ ^ 2) + ρ ^ 2 * (2 : ℝ) ^ (-(2 * r))) := by
    calc (1 - ρ ^ 2) * (2 : ℝ) ^ (-(2 * r)) * ((1 - ρ ^ 2) * (2 : ℝ) ^ (2 * r) + ρ ^ 2)
        = (1 - ρ ^ 2) * ((1 - ρ ^ 2) * ((2 : ℝ) ^ (-(2 * r)) * (2 : ℝ) ^ (2 * r)) +
            ρ ^ 2 * (2 : ℝ) ^ (-(2 * r))) := by ring
      _ = (1 - ρ ^ 2) * ((1 - ρ ^ 2) + ρ ^ 2 * (2 : ℝ) ^ (-(2 * r))) := by rw [hinv, mul_one]
  rw [hmul]
  have hinv_lt : (2 : ℝ) ^ (-(2 * r)) < 1 := by
    have h := mul_lt_mul_of_pos_left h2r_gt1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(2 * r)))
    rw [hinv, mul_one] at h
    exact h
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hinner : 1 - ρ ^ 2 + ρ ^ 2 * (2 : ℝ) ^ (-(2 * r)) < 1 := by nlinarith
  have hfin := mul_lt_mul_of_pos_left hinner h1ρ2
  linarith

/-- **Theorem 16 (`fusion_phase_boundary_exact`, `α = 1`)**:
Exact phase boundary for time-agnostic Blind-Fusion against pure archival memory `2^(-2b/M)`:
`D_fusion < 2^(-2b/M) ↔ U / (1 + U) < ρ^2` where `U = 2^(2b/M) * (1 - 2^(-2 b_addr / M))`. -/
theorem fusion_phase_boundary_exact {M b b_addr ρ : ℝ}
    (hM : 0 < M) (hba : 0 ≤ b_addr) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let U := (2 : ℝ) ^ (2 * b / M) * (1 - (2 : ℝ) ^ (-(2 * b_addr / M)))
    (1 - ρ ^ 2) / ((1 - ρ ^ 2) * (2 : ℝ) ^ (2 * (b - b_addr) / M) + ρ ^ 2) <
        (2 : ℝ) ^ (-(2 * b / M)) ↔
      U / (1 + U) < ρ ^ 2 := by
  intro U
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hE_pos : 0 < (2 : ℝ) ^ (2 * b / M) := by positivity
  have hinvE : (2 : ℝ) ^ (-(2 * b / M)) * (2 : ℝ) ^ (2 * b / M) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have hsplit : (2 : ℝ) ^ (2 * (b - b_addr) / M) =
      (2 : ℝ) ^ (2 * b / M) * (2 : ℝ) ^ (-(2 * b_addr / M)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp [hM.ne']
    ring
  have hba_le1 : (2 : ℝ) ^ (-(2 * b_addr / M)) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (neg_nonpos.mpr (by positivity) : -(2 * b_addr / M) ≤ 0)
    simpa using h
  have hU_nn : 0 ≤ U := mul_nonneg hE_pos.le (by linarith)
  have h1U : 0 < 1 + U := by linarith
  have hden : 0 < (1 - ρ ^ 2) * (2 : ℝ) ^ (2 * (b - b_addr) / M) + ρ ^ 2 := by positivity
  rw [div_lt_iff₀ hden, div_lt_iff₀ h1U]
  have hscale :
      1 - ρ ^ 2 < (2 : ℝ) ^ (-(2 * b / M)) * ((1 - ρ ^ 2) * (2 : ℝ) ^ (2 * (b - b_addr) / M) + ρ ^ 2) ↔
      (2 : ℝ) ^ (2 * b / M) * (1 - ρ ^ 2) <
        (1 - ρ ^ 2) * (2 : ℝ) ^ (2 * (b - b_addr) / M) + ρ ^ 2 := by
    constructor <;> intro h
    · have hm := mul_lt_mul_of_pos_left h hE_pos
      have hrew : (2 : ℝ) ^ (2 * b / M) *
          ((2 : ℝ) ^ (-(2 * b / M)) * ((1 - ρ ^ 2) * (2 : ℝ) ^ (2 * (b - b_addr) / M) + ρ ^ 2)) =
          ((2 : ℝ) ^ (-(2 * b / M)) * (2 : ℝ) ^ (2 * b / M)) *
            ((1 - ρ ^ 2) * (2 : ℝ) ^ (2 * (b - b_addr) / M) + ρ ^ 2) := by ring
      rw [hrew, hinvE, one_mul] at hm
      exact hm
    · have hm := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(2 * b / M)))
      have hrew : (2 : ℝ) ^ (-(2 * b / M)) * ((2 : ℝ) ^ (2 * b / M) * (1 - ρ ^ 2)) =
          ((2 : ℝ) ^ (-(2 * b / M)) * (2 : ℝ) ^ (2 * b / M)) * (1 - ρ ^ 2) := by ring
      rw [hrew, hinvE, one_mul] at hm
      exact hm
  rw [hscale, hsplit]
  dsimp [U]
  constructor <;> intro h <;> linarith

/-- **Theorem 17 (`binary_blind_fusion_llr_cutoff`)**:
Homogeneous blind binary cache + single-coordinate Bayes LLR cutoff (Theorem 4B(1)):
For all `0 < p_c ≤ p < 1/2` and EVERY `μ, y ∈ ℝ`, the Bayes posterior odds ratio stays
strictly above `1`, so the Bayes MAP decoder ignores the live observation identically. -/
theorem binary_blind_fusion_llr_cutoff {p_c p μ y : ℝ}
    (hpc0 : 0 < p_c) (hpc_le : p_c ≤ p) (hp_half : p < 1 / 2) :
    1 < ((1 - p_c) / p_c) *
      (((1 - p) * Real.exp (μ * y) + p * Real.exp (-(μ * y))) /
       (p * Real.exp (μ * y) + (1 - p) * Real.exp (-(μ * y)))) := by
  have hp0 : 0 < p := lt_of_lt_of_le hpc0 hpc_le
  have h1p : 0 < 1 - p := by linarith
  have he1 : 0 < Real.exp (μ * y) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(μ * y)) := Real.exp_pos _
  have hden : 0 < p_c * (p * Real.exp (μ * y) + (1 - p) * Real.exp (-(μ * y))) := by positivity
  rw [div_mul_div_comm, one_lt_div hden]
  have hdiff :
      (1 - p_c) * ((1 - p) * Real.exp (μ * y) + p * Real.exp (-(μ * y))) -
        p_c * (p * Real.exp (μ * y) + (1 - p) * Real.exp (-(μ * y))) =
      (1 - p_c - p) * Real.exp (μ * y) + (p - p_c) * Real.exp (-(μ * y)) := by ring
  have ht1 : 0 < (1 - p_c - p) * Real.exp (μ * y) := mul_pos (by linarith) he1
  have ht2 : 0 ≤ (p - p_c) * Real.exp (-(μ * y)) := mul_nonneg (by linarith) he2.le
  linarith

/-- Binary entropy `H₂(x)` in bits for `x ∈ (0, 1)`. -/
noncomputable def binEntBits (x : ℝ) : ℝ :=
  (-x * Real.log x - (1 - x) * Real.log (1 - x)) / Real.log 2

/-- Binary convolution `p ⋆ q = p + (1 - 2 p) q`. -/
def binConv (p q : ℝ) : ℝ := p + (1 - 2 * p) * q

private lemma binEntBits_strictMono_half {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2) :
    binEntBits a < binEntBits b := by
  have hb0 : 0 < b := lt_trans ha0 hab
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl : 0 < binKL a b := binKL_pos_of_ne ha0 ha1 hb0 hb1 (ne_of_lt hab)
  have hrat : 1 ≤ (1 - b) / b := (one_le_div hb0).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log ((1 - b) / b) := Real.log_nonneg hrat
  have hnat_diff :
      (-b * Real.log b - (1 - b) * Real.log (1 - b)) -
        (-a * Real.log a - (1 - a) * Real.log (1 - a)) =
      (b - a) * Real.log ((1 - b) / b) + binKL a b := by
    unfold binKL
    rw [Real.log_div h1b.ne' hb0.ne', Real.log_div ha0.ne' hb0.ne',
      Real.log_div h1a.ne' h1b.ne']
    ring
  have hnat_pos :
      -a * Real.log a - (1 - a) * Real.log (1 - a) <
        -b * Real.log b - (1 - b) * Real.log (1 - b) := by
    have hprod : 0 ≤ (b - a) * Real.log ((1 - b) / b) := mul_nonneg (by linarith) hlog_nn
    linarith
  unfold binEntBits
  exact div_lt_div_of_pos_right hnat_pos hlog2

/-- **Theorem 18 (`binary_wz_strictly_between_twosided_and_ra`)**:
Exact strict binary 4-tier hierarchy kernel (Theorem 4B): for `0 < q < p < 1/2`,
`H₂(p) - H₂(q) < H₂(p ⋆ q) - H₂(q) < 1 - H₂(q)`. -/
theorem binary_wz_strictly_between_twosided_and_ra {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp : p < 1 / 2) :
    binEntBits p - binEntBits q < binEntBits (binConv p q) - binEntBits q ∧
    binEntBits (binConv p q) - binEntBits q < 1 - binEntBits q := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hlt1 : p < binConv p q := by
    unfold binConv
    nlinarith
  have hlt2 : binConv p q < 1 / 2 := by
    unfold binConv
    nlinarith
  have h1 : binEntBits p < binEntBits (binConv p q) :=
    binEntBits_strictMono_half hp0 hlt1 hlt2.le
  have h2 : binEntBits (binConv p q) < binEntBits (1 / 2) :=
    binEntBits_strictMono_half (lt_trans hp0 hlt1) hlt2 le_rfl
  have hhalf : binEntBits (1 / 2) = 1 := by
    unfold binEntBits
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, one_div, Real.log_inv]
    field_simp [hlog2]
    ring
  rw [hhalf] at h2
  exact ⟨by linarith, by linarith⟩

/-! ## Section 3: T7 Hidden Reference Provenance & BPSK Non-Gaussian Break (Theorem 5) -/

/-- Normalized signal-subspace cross-correlation `β_s(γ, ρ, κ) = (ρ*γ + κ) / (1 + γ)`. -/
noncomputable def betaS (γ ρ κ : ℝ) : ℝ := (ρ * γ + κ) / (1 + γ)

/-- Optimal linear-MMSE reference fusion weight `c_2` on signal subspace `P_r`. -/
noncomputable def fusionWeightC2 (γ ρ κ : ℝ) : ℝ :=
  γ * (ρ - betaS γ ρ κ) / ((1 + γ) * (1 - (betaS γ ρ κ) ^ 2))

/-- **Theorem 19 (`t7_confounding_line_iff`)**:
For `γ > 0`, hypothesis `(ρ, κ)` produces identical signal-subspace correlation `β_s` to
fresh same-state capture `(1, 0)` iff `ρ * γ + κ = γ`. -/
theorem t7_confounding_line_iff {γ ρ κ : ℝ} (hγ : 0 < γ) :
    betaS γ ρ κ = betaS γ 1 0 ↔ ρ * γ + κ = γ := by
  unfold betaS
  have hden : 1 + γ ≠ 0 := by linarith
  constructor
  · intro h
    have hm := congrArg (fun z => z * (1 + γ)) h
    rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hm
    linarith
  · intro h
    rw [h, one_mul, add_zero]

/-- **Theorem 20 (`t7_confounding_negative_weight_exists`)**:
For EVERY `γ > 0`, there exists a valid provenance hypothesis `(ρ, κ) ∈ [0, 1]^2` on the
exact confounding line `β_s(γ, ρ, κ) = β_s(γ, 1, 0)` whose Bayes-optimal fusion weight `c_2`
is STRICTLY NEGATIVE while `c_2(1, 0) > 0`. -/
theorem t7_confounding_negative_weight_exists {γ : ℝ} (hγ : 0 < γ) :
    0 < fusionWeightC2 γ 1 0 ∧
    ∃ ρ κ : ℝ,
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ κ ∧ κ ≤ 1 ∧
      betaS γ ρ κ = betaS γ 1 0 ∧
      fusionWeightC2 γ ρ κ < 0 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hβ_fresh : betaS γ 1 0 = γ / (1 + γ) := by unfold betaS; ring
  have hden_pos : 0 < 1 - (betaS γ 1 0) ^ 2 := by
    rw [hβ_fresh]
    have hlt : γ / (1 + γ) < 1 := (div_lt_one h1γ).mpr (by linarith)
    have hnn : 0 ≤ γ / (1 + γ) := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold fusionWeightC2
    rw [hβ_fresh]
    have hnum : 0 < γ * (1 - γ / (1 + γ)) := by
      have hlt : γ / (1 + γ) < 1 := (div_lt_one h1γ).mpr (by linarith)
      exact mul_pos hγ (by linarith)
    have hd : 0 < (1 + γ) * (1 - (γ / (1 + γ)) ^ 2) := by
      rw [← hβ_fresh]
      exact mul_pos h1γ hden_pos
    exact div_pos hnum hd
  · refine ⟨1 - min 1 γ / γ, min 1 γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hdiv : min 1 γ / γ ≤ 1 := (div_le_one hγ).mpr (min_le_right 1 γ)
      linarith
    · have hdiv : 0 ≤ min 1 γ / γ := div_nonneg (le_min (by norm_num) hγ.le) hγ.le
      linarith
    · exact le_min (by norm_num) hγ.le
    · exact min_le_left 1 γ
    · rw [t7_confounding_line_iff hγ]
      field_simp [hγ.ne']
      ring
    · unfold fusionWeightC2
      have hbe : betaS γ (1 - min 1 γ / γ) (min 1 γ) = betaS γ 1 0 := by
        rw [t7_confounding_line_iff hγ]
        field_simp [hγ.ne']
        ring
      rw [hbe, hβ_fresh]
      have hlt : 1 - min 1 γ / γ < γ / (1 + γ) := by
        rcases le_total 1 γ with h1 | h1
        · rw [min_eq_left h1]
          have hdiff : γ / (1 + γ) - (1 - 1 / γ) = 1 / (γ * (1 + γ)) := by
            field_simp [hγ.ne', h1γ.ne']
            ring
          have hpos : 0 < 1 / (γ * (1 + γ)) := by positivity
          linarith
        · rw [min_eq_right h1, div_self hγ.ne', sub_self]
          positivity
      have hnum : γ * (1 - min 1 γ / γ - γ / (1 + γ)) < 0 :=
        mul_neg_of_pos_of_neg hγ (by linarith)
      have hd : 0 < (1 + γ) * (1 - (γ / (1 + γ)) ^ 2) := by
        rw [← hβ_fresh]
        exact mul_pos h1γ hden_pos
      exact div_neg_of_neg_of_pos hnum hd

/-- Real per-DOF bivariate Gaussian Bhattacharyya exponent `B_ℝ(β₁, β₂)`. -/
noncomputable def bhattReal (β1 β2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 - ((β1 + β2) / 2) ^ 2) / Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2)))

/-- **Theorem 21 (`t7_bhattacharyya_nonneg`)**:
For all `β1, β2 ∈ (-1, 1)`, `0 ≤ bhattReal β1 β2`. -/
theorem t7_bhattacharyya_nonneg {β1 β2 : ℝ}
    (h1l : -1 < β1) (h1u : β1 < 1) (h2l : -1 < β2) (h2u : β2 < 1) :
    0 ≤ bhattReal β1 β2 := by
  have h1sq : 0 < 1 - β1 ^ 2 := by nlinarith
  have h2sq : 0 < 1 - β2 ^ 2 := by nlinarith
  have hprod : 0 < (1 - β1 ^ 2) * (1 - β2 ^ 2) := mul_pos h1sq h2sq
  have hsqrt_pos : 0 < Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2)) := Real.sqrt_pos.mpr hprod
  have hmid : 0 < 1 - ((β1 + β2) / 2) ^ 2 := by nlinarith
  have hdiff_id :
      (1 - ((β1 + β2) / 2) ^ 2) ^ 2 - (1 - β1 ^ 2) * (1 - β2 ^ 2) =
        ((β1 - β2) ^ 2 / 16) * ((β1 + β2) ^ 2 + 4 * (1 + β1 * β2) + 4) := by ring
  have hfac_pos : 0 < (β1 + β2) ^ 2 + 4 * (1 + β1 * β2) + 4 := by
    have hab : -1 < β1 * β2 := by nlinarith
    nlinarith [sq_nonneg (β1 + β2)]
  have hsq_ge : (1 - β1 ^ 2) * (1 - β2 ^ 2) ≤ (1 - ((β1 + β2) / 2) ^ 2) ^ 2 := by
    have hnn : 0 ≤ ((β1 - β2) ^ 2 / 16) * ((β1 + β2) ^ 2 + 4 * (1 + β1 * β2) + 4) := by
      positivity
    linarith
  have hge : Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2)) ≤ 1 - ((β1 + β2) / 2) ^ 2 := by
    calc Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2))
        ≤ Real.sqrt ((1 - ((β1 + β2) / 2) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq_ge
      _ = 1 - ((β1 + β2) / 2) ^ 2 := Real.sqrt_sq hmid.le
  unfold bhattReal
  exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hsqrt_pos).mpr hge))

/-- **Theorem 22 (`t7_bhattacharyya_eq_zero_iff`)**:
For all `β1, β2 ∈ (-1, 1)`, `bhattReal β1 β2 = 0 ↔ β1 = β2`. -/
theorem t7_bhattacharyya_eq_zero_iff {β1 β2 : ℝ}
    (h1l : -1 < β1) (h1u : β1 < 1) (h2l : -1 < β2) (h2u : β2 < 1) :
    bhattReal β1 β2 = 0 ↔ β1 = β2 := by
  have h1sq : 0 < 1 - β1 ^ 2 := by nlinarith
  have h2sq : 0 < 1 - β2 ^ 2 := by nlinarith
  have hprod : 0 < (1 - β1 ^ 2) * (1 - β2 ^ 2) := mul_pos h1sq h2sq
  have hsqrt_pos : 0 < Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2)) := Real.sqrt_pos.mpr hprod
  have hmid : 0 < 1 - ((β1 + β2) / 2) ^ 2 := by nlinarith
  have hdiff_id :
      (1 - ((β1 + β2) / 2) ^ 2) ^ 2 - (1 - β1 ^ 2) * (1 - β2 ^ 2) =
        ((β1 - β2) ^ 2 / 16) * ((β1 + β2) ^ 2 + 4 * (1 + β1 * β2) + 4) := by ring
  have hfac_pos : 0 < (β1 + β2) ^ 2 + 4 * (1 + β1 * β2) + 4 := by
    have hab : -1 < β1 * β2 := by nlinarith
    nlinarith [sq_nonneg (β1 + β2)]
  constructor
  · intro h0
    unfold bhattReal at h0
    have hlog0 : Real.log ((1 - ((β1 + β2) / 2) ^ 2) /
        Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2))) = 0 := by linarith
    have hrat1 : (1 - ((β1 + β2) / 2) ^ 2) /
        Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2)) = 1 := by
      have hrpos : 0 < (1 - ((β1 + β2) / 2) ^ 2) /
          Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2)) := div_pos hmid hsqrt_pos
      rw [← Real.exp_log hrpos, hlog0, Real.exp_zero]
    have heq_s : 1 - ((β1 + β2) / 2) ^ 2 = Real.sqrt ((1 - β1 ^ 2) * (1 - β2 ^ 2)) :=
      (div_eq_one_iff_eq hsqrt_pos.ne').mp hrat1
    have hsq_eq : (1 - ((β1 + β2) / 2) ^ 2) ^ 2 = (1 - β1 ^ 2) * (1 - β2 ^ 2) := by
      rw [heq_s, Real.sq_sqrt hprod.le]
    have hmul0 : ((β1 - β2) ^ 2 / 16) * ((β1 + β2) ^ 2 + 4 * (1 + β1 * β2) + 4) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · have hsq0 : (β1 - β2) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq0]
    · linarith
  · intro heq
    subst heq
    unfold bhattReal
    have hsimpl : ((β1 + β1) / 2) ^ 2 = β1 ^ 2 := by ring
    have hsq : Real.sqrt ((1 - β1 ^ 2) * (1 - β1 ^ 2)) = 1 - β1 ^ 2 := by
      rw [← sq, Real.sqrt_sq h1sq.le]
    rw [hsimpl, hsq, div_self h1sq.ne', Real.log_one, mul_zero]

/-- Closed-form excess NLL when exact duplicate is naively treated as fresh. -/
noncomputable def deltaNLLDup (γ : ℝ) : ℝ :=
  γ / (1 + 2 * γ) - (1 / 2 : ℝ) * Real.log ((1 + 2 * γ) / (1 + γ))

/-- Closed-form excess NLL when mismatched capture is naively treated as fresh. -/
noncomputable def deltaNLLMis (γ : ℝ) : ℝ :=
  γ * (1 + γ) / (1 + 2 * γ) - (1 / 2 : ℝ) * Real.log ((1 + 2 * γ) / (1 + γ))

/-- Closed-form excess NLL when stale capture `(ρ, 0)` is naively treated as fresh. -/
noncomputable def deltaNLLStale (γ ρ : ℝ) : ℝ :=
  γ * (1 - ρ) * (1 + γ) / (1 + 2 * γ) -
    (1 / 2 : ℝ) * Real.log ((1 + 2 * γ) * (1 + γ * (1 - ρ ^ 2)) / ((1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2))

/-- **Theorem 23 (`t7_dup_nll_bounds`)**:
For every `γ > 0`, `0 < deltaNLLDup γ < (1 - Real.log 2) / 2`. -/
theorem t7_dup_nll_bounds {γ : ℝ} (hγ : 0 < γ) :
    0 < deltaNLLDup γ ∧ deltaNLLDup γ < (1 - Real.log 2) / 2 := by
  have h1γ : 0 < 1 + γ := by linarith
  have h12γ : 0 < 1 + 2 * γ := by linarith
  refine ⟨?_, ?_⟩
  · unfold deltaNLLDup
    have hlog := Real.log_le_sub_one_of_pos (div_pos h12γ h1γ)
    have hsub : (1 + 2 * γ) / (1 + γ) - 1 = γ / (1 + γ) := by
      field_simp [h1γ.ne']
      ring
    have hgap : γ / (1 + 2 * γ) - (1 / 2 : ℝ) * (γ / (1 + γ)) =
        γ / (2 * (1 + 2 * γ) * (1 + γ)) := by
      field_simp [h1γ.ne', h12γ.ne']
      ring
    have hpos : 0 < γ / (2 * (1 + 2 * γ) * (1 + γ)) := by positivity
    linarith
  · unfold deltaNLLDup
    have hrat_pos : 0 < 2 * (1 + γ) / (1 + 2 * γ) := by positivity
    have hrat_ne1 : 2 * (1 + γ) / (1 + 2 * γ) ≠ 1 := by
      intro heq
      have hm := (div_eq_one_iff_eq h12γ.ne').mp heq
      linarith
    have hlog_lt := Real.log_lt_sub_one_of_pos hrat_pos hrat_ne1
    have hlog_rew : Real.log (2 * (1 + γ) / (1 + 2 * γ)) =
        Real.log 2 - Real.log ((1 + 2 * γ) / (1 + γ)) := by
      rw [Real.log_div (by positivity) h12γ.ne', Real.log_mul (by norm_num) h1γ.ne',
        Real.log_div h12γ.ne' h1γ.ne']
      ring
    have hsub_rew : 2 * (1 + γ) / (1 + 2 * γ) - 1 = 1 / (1 + 2 * γ) := by
      field_simp [h12γ.ne']
      ring
    have hdiff_rew : (1 - 2 * (γ / (1 + 2 * γ))) = 1 / (1 + 2 * γ) := by
      field_simp [h12γ.ne']
      ring
    linarith

/-- **Theorem 24 (`t7_mis_gt_dup_nll`)**:
For every `γ > 0`, `deltaNLLMis γ = deltaNLLDup γ + γ^2 / (1 + 2*γ) > deltaNLLDup γ`. -/
theorem t7_mis_gt_dup_nll {γ : ℝ} (hγ : 0 < γ) :
    deltaNLLMis γ = deltaNLLDup γ + γ ^ 2 / (1 + 2 * γ) ∧
    deltaNLLDup γ < deltaNLLMis γ := by
  have h12γ : 0 < 1 + 2 * γ := by linarith
  have heq : deltaNLLMis γ = deltaNLLDup γ + γ ^ 2 / (1 + 2 * γ) := by
    unfold deltaNLLMis deltaNLLDup
    field_simp [h12γ.ne']
    ring
  have hpos : 0 < γ ^ 2 / (1 + 2 * γ) := by positivity
  exact ⟨heq, by linarith⟩

/-- **Theorem 25 (`t7_stale_nll_pos`)**:
Strict positivity of stale-as-fresh conditional predictive excess NLL for ALL `γ > 0`
and ALL `ρ ∈ [0, 1)` (Theorem 5(4)). -/
theorem t7_stale_nll_pos {γ ρ : ℝ} (hγ : 0 < γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < deltaNLLStale γ ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1γ : 0 < 1 + γ := by linarith
  have h12γ : 0 < 1 + 2 * γ := by linarith
  have hden : 0 < (1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2 := by
    have hrew : (1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2 = 1 + 2 * γ + (1 - ρ ^ 2) * γ ^ 2 := by ring
    rw [hrew]
    positivity
  have hnum : 0 < (1 + 2 * γ) * (1 + γ * (1 - ρ ^ 2)) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnum hden)
  have hsub : (1 + 2 * γ) * (1 + γ * (1 - ρ ^ 2)) / ((1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2) - 1 =
      γ * (1 - ρ ^ 2) * (1 + γ) / ((1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2) := by
    rw [div_sub_one hden.ne']
    congr 1
    ring
  have hlt_num : γ * (1 - ρ ^ 2) * (1 + γ) < 2 * (γ * (1 - ρ) * (1 + γ)) := by
    have hrew : 2 * (γ * (1 - ρ) * (1 + γ)) - γ * (1 - ρ ^ 2) * (1 + γ) =
        γ * (1 - ρ) ^ 2 * (1 + γ) := by ring
    have hpos : 0 < γ * (1 - ρ) ^ 2 * (1 + γ) := by positivity
    linarith
  have hlt_den : 1 + 2 * γ < (1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2 := by
    have hrew : ((1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2) - (1 + 2 * γ) = (1 - ρ ^ 2) * γ ^ 2 := by ring
    have hpos : 0 < (1 - ρ ^ 2) * γ ^ 2 := by positivity
    linarith
  have hcmp :
      γ * (1 - ρ ^ 2) * (1 + γ) / ((1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2) <
        2 * (γ * (1 - ρ) * (1 + γ)) / (1 + 2 * γ) := by
    rw [div_lt_div_iff₀ hden h12γ]
    have h1 : γ * (1 - ρ ^ 2) * (1 + γ) * (1 + 2 * γ) <
        2 * (γ * (1 - ρ) * (1 + γ)) * (1 + 2 * γ) :=
      mul_lt_mul_of_pos_right hlt_num h12γ
    have h2 : 2 * (γ * (1 - ρ) * (1 + γ)) * (1 + 2 * γ) <
        2 * (γ * (1 - ρ) * (1 + γ)) * ((1 + γ) ^ 2 - ρ ^ 2 * γ ^ 2) :=
      mul_lt_mul_of_pos_left hlt_den (by positivity)
    linarith
  have h2 : 2 * (γ * (1 - ρ) * (1 + γ)) / (1 + 2 * γ) =
      2 * (γ * (1 - ρ) * (1 + γ) / (1 + 2 * γ)) := by ring
  unfold deltaNLLStale
  linarith

/-- **Theorem 26 (`t7_law_of_total_variance`)**:
Exact finite-mixture law of total variance decomposition. -/
theorem t7_law_of_total_variance {H : ℕ} (w μ v : Fin H → ℝ)
    (hw : ∑ h : Fin H, w h = 1) :
    let μbar := ∑ h : Fin H, w h * μ h
    (∑ h : Fin H, w h * (v h + (μ h) ^ 2)) - μbar ^ 2 =
      (∑ h : Fin H, w h * v h) + (∑ h : Fin H, w h * (μ h - μbar) ^ 2) := by
  intro μbar
  have h1 : ∑ h : Fin H, w h * (v h + (μ h) ^ 2) =
      (∑ h : Fin H, w h * v h) + (∑ h : Fin H, w h * (μ h) ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h2 : ∑ h : Fin H, w h * (μ h - μbar) ^ 2 =
      (∑ h : Fin H, w h * (μ h) ^ 2) - 2 * μbar * (∑ h : Fin H, w h * μ h) +
        μbar ^ 2 * (∑ h : Fin H, w h) := by
    have hexp : ∀ h : Fin H, w h * (μ h - μbar) ^ 2 =
        w h * (μ h) ^ 2 - (2 * μbar) * (w h * μ h) + μbar ^ 2 * w h := fun h => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, hw]
  change (∑ h : Fin H, w h * v h) + (∑ h : Fin H, w h * (μ h) ^ 2) - μbar ^ 2 =
    (∑ h : Fin H, w h * v h) +
      ((∑ h : Fin H, w h * (μ h) ^ 2) - 2 * μbar * μbar + μbar ^ 2 * 1)
  ring

/-- **Theorem 27 (`bpsk_fourth_mixed_cumulant`)**:
Exact BPSK 4th-mixed-cumulant non-Gaussian identifiability witness (Theorem 5(2), Q6):
1. For the explicit 4-state equiprobable BPSK pair `(S₁, S₂) ∈ {±σ_s}²` with
   `P(S₁ = S₂) = (1+ρ)/2`, `P(S₁ = -S₂) = (1-ρ)/2`, the exact moments satisfy
   `E[S₁²] = σ_s²`, `E[S₁ S₂] = ρ σ_s²`, `E[S₁³ S₂] = ρ σ_s⁴`, and
   `cum(S₁, S₁, S₁, S₂) = E[S₁³ S₂] - 3 E[S₁²] E[S₁ S₂] = -2 ρ σ_s⁴`.
2. Adding independent zero-mean jointly Gaussian noise `(N₁, N₂)` with arbitrary variance
   `σ_n²` and arbitrary correlation `κ` (satisfying Isserlis `E[N₁³ N₂] = 3 κ σ_n⁴`),
   the observed mixed fourth cumulant is identically `-2 ρ σ_s⁴` — completely invariant
   to `(κ, σ_n)`. -/
theorem bpsk_fourth_mixed_cumulant (ρ κ σ_s σ_n : ℝ) :
    let wSame := (1 + ρ) / 4
    let wOpp := (1 - ρ) / 4
    let eS2 := wSame * σ_s ^ 2 + wOpp * σ_s ^ 2 + wOpp * (-σ_s) ^ 2 + wSame * (-σ_s) ^ 2
    let eS12 := wSame * (σ_s * σ_s) + wOpp * (σ_s * (-σ_s)) +
      wOpp * ((-σ_s) * σ_s) + wSame * ((-σ_s) * (-σ_s))
    let eS31 := wSame * (σ_s ^ 3 * σ_s) + wOpp * (σ_s ^ 3 * (-σ_s)) +
      wOpp * ((-σ_s) ^ 3 * σ_s) + wSame * ((-σ_s) ^ 3 * (-σ_s))
    let eO2 := eS2 + σ_n ^ 2
    let eO12 := eS12 + κ * σ_n ^ 2
    let eO31 := eS31 + 3 * eS2 * (κ * σ_n ^ 2) + 3 * eS12 * σ_n ^ 2 + 3 * κ * σ_n ^ 4
    eS2 = σ_s ^ 2 ∧
    eS12 = ρ * σ_s ^ 2 ∧
    eS31 = ρ * σ_s ^ 4 ∧
    eS31 - 3 * eS2 * eS12 = -2 * ρ * σ_s ^ 4 ∧
    eO31 - 3 * eO2 * eO12 = -2 * ρ * σ_s ^ 4 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-! ## Section 4: Standard Kernel Axiom Audit (All 27 Root Theorems) -/

#print axioms cvar_kernel_energy_avg_bound
#print axioms cvar_zero_leak_bound
#print axioms cvar_global_floor_bound
#print axioms cvar_localized_sidelobe_bound
#print axioms support_hit_count_bound
#print axioms k_min_cvar_lower
#print axioms charge_one_tv_hybrid
#print axioms gaussian_chi2_dv_multiplier
#print axioms multi_active_markov_survival
#print axioms full_circle_alternating_kl_lower
#print axioms gaussian_waterfilling_regime1_opt
#print axioms gaussian_waterfilling_regime2_opt
#print axioms phase_boundary_rho_star_gauss
#print axioms three_region_phase_diagram_exact
#print axioms blind_fusion_strictly_worse_than_wz
#print axioms fusion_phase_boundary_exact
#print axioms binary_blind_fusion_llr_cutoff
#print axioms binary_wz_strictly_between_twosided_and_ra
#print axioms t7_confounding_line_iff
#print axioms t7_confounding_negative_weight_exists
#print axioms t7_bhattacharyya_nonneg
#print axioms t7_bhattacharyya_eq_zero_iff
#print axioms t7_dup_nll_bounds
#print axioms t7_mis_gt_dup_nll
#print axioms t7_stale_nll_pos
#print axioms t7_law_of_total_variance
#print axioms bpsk_fourth_mixed_cumulant

end Stage8Math.M8MemoryTradeoff
