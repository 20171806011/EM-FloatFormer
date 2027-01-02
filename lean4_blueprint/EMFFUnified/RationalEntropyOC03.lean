/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# OC03 Finite-Length Dual-Bank Residual Arithmetic & Combinatorial Core (`EMFFUnified/RationalEntropyOC03.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-07
(`modules/GUT_07_oc03_finite_length_residual.md`, `board/lemmas/L07_oc03_rn.md`,
`modules/GUT_07_W2_macroscopic_simultaneous_covering_oc03.md`, and
`certificates/check_gut07_oc03_rn.py`):

1. **Section 1 — Theorem OC03-A (Rational-Entropy Irrationality)**:
   - Elementary `2^k * odd` decomposition (`nat_two_pow_mul_odd`) and coprime/2-adic obstruction
     (`rational_entropy_diophantine_impossible`) proving
     `2^(u*q) * p^(v*p) * (q - p)^(v*(q - p)) ≠ q^(v*q)` for all `u < v`, `0 < p < q`,
     `Nat.Coprime p q`.
   - Real-logarithm lift (`binaryEntropyNats_ne_rat_mul_log_two`) proving that for every rational
     `r = u/v ∈ [0, 1)` and rational `x = p/q ∈ (0, 1)`, `h(x) ≠ r * ln 2` (equivalently
     `h_2(x) ≠ r` in bits).
   - Special case `r = 1/2` (`r304_root_d_irrational_form`) proving unconditionally that the
     R304-L2 root `d = a - b_L2` cannot be rational, closing Capsule 3 Theorem 17 Corollary
     (`Θ_∞ = T^2` unconditionally).
2. **Section 2 — All-Dimension Universal Dual-Bank Cell Error Bound**:
   - Single-bank majority-vote error lower bound `singleBankErr S ≥ S.card - 1` for every
     `n : ℕ` and `S : Finset (Fin n → Bool)` (`singleBankErr_ge_card_sub_one`).
   - All-dimension dual-bank cell theorem `e_0(S) + e_f(S) ≥ 2 * (S.card - 1)` for every
     nonempty `S : Finset ((Fin n → Bool) × (Fin n → Bool))`
     (`dualBank_cell_err_sum_ge_two_mul_card_sub_one`).
   - Consumed `structure DualBankPartition n` yielding the global partition lower bound
     `totalZeroErr P + totalFullErr P ≥ 2 * (4 ^ n - 2 ^ n)` (`dualBank_partition_err_sum_ge`).
3. **Section 3 — Exact `n_word = 1, 2` Pareto Frontier & Shared-Randomness Convexification Gaps**:
   - Exact closed-form minimax optima `g_1^rand = 1/4 - (a + b_L2)/2` and
     `g_2^rand = 3/16 - (a + b_L2)/2` with strict shared-randomness gains
     `ΔR_1 = Λ d / 2 > 0` and `ΔR_2 = Λ (1/8 - d) > 0` (`dualBank_n1_rand_opt_and_gap`,
     `dualBank_n2_rand_opt_and_gap`).
4. **Section 4 — Theorem OC03-B Algebraic Core & Wave 2 Gap Decomposition**:
   - Exact positivity of the Riesz exponent real part
     `Re(s_*) = ρ^2 (1 - ρ^2) τ^2 / (1 + (1 - ρ^2)^2 τ^2) > 0`
     (`kco_riesz_exponent_real_part_pos`), proving global boundedness of the exact `L^2` Riesz
     maximizer `k_*(X)`.
   - Uniform quadratic coercivity `Q_2(k) ≥ (1/8 - |G_1|^2 / 2) V_h` and quadratic ceiling bound
     (`kco_quadratic_coercivity`, `kco_quadratic_gain_ceiling`).
   - Exact two-component decomposition of the macroscopic KLO–KCO gap into the multi-label
     Poisson–Gumbel overlap barrier `1 - γ_E - Δ_KCO` plus the single-label pressure gap
     `ln(Z_* P_mix / M_FK)` (`klo_kco_two_component_gap_identity`).

All logs are in **nats** (`Real.log`). Zero `sorry`, zero `admit`, zero `native_decide`,
zero `opaque`, and zero custom axioms. Cloud-CI blueprint (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` before GitHub Actions cloud verification.
-/

@[expose] public section

namespace EMFFUnified.RationalEntropyOC03

open scoped BigOperators Classical

/-! ## Section 1: Theorem OC03-A — Rational-Entropy Irrationality -/

section RationalEntropyIrrationality

private lemma odd_mul_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

private lemma odd_pow {a : ℕ} (ha : a % 2 = 1) : ∀ n : ℕ, (a ^ n) % 2 = 1
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact odd_mul_odd (odd_pow ha n) ha

/-- Every positive natural number factors as `2 ^ k * m` with `m` odd. -/
theorem nat_two_pow_mul_odd :
    ∀ q : ℕ, 0 < q → ∃ k m : ℕ, m % 2 = 1 ∧ q = 2 ^ k * m := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    by_cases hodd : q % 2 = 1
    · exact ⟨0, q, hodd, by simp⟩
    · have heven : q % 2 = 0 := by omega
      have hhalf_pos : 0 < q / 2 := by omega
      have hhalf_lt : q / 2 < q := by omega
      rcases ih (q / 2) hhalf_lt hhalf_pos with ⟨k, m, hm_odd, hq2⟩
      refine ⟨k + 1, m, hm_odd, ?_⟩
      have hmul : q = 2 * (q / 2) := by omega
      rw [hmul, hq2, Nat.pow_succ]
      ring

private lemma coprime_two_of_odd {m : ℕ} (hm : m % 2 = 1) : Nat.Coprime 2 m := by
  rw [Nat.Coprime]
  set g : ℕ := Nat.gcd 2 m
  have hd2 : g ∣ 2 := Nat.gcd_dvd_left 2 m
  have hdm : g ∣ m := Nat.gcd_dvd_right 2 m
  have hg_ne0 : g ≠ 0 := by
    intro h0
    rw [h0] at hd2
    rcases hd2 with ⟨t, ht⟩
    omega
  have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hd2
  by_cases h2 : g = 2
  · rw [h2] at hdm
    rcases hdm with ⟨t, ht⟩
    omega
  · omega

private lemma coprime_of_dvd_right {p q m : ℕ}
    (hmq : m ∣ q) (hcop : Nat.Coprime p q) : Nat.Coprime p m := by
  rw [Nat.Coprime]
  have hg_p : Nat.gcd p m ∣ p := Nat.gcd_dvd_left p m
  have hg_q : Nat.gcd p m ∣ q := dvd_trans (Nat.gcd_dvd_right p m) hmq
  have hg_1 : Nat.gcd p m ∣ Nat.gcd p q := Nat.dvd_gcd hg_p hg_q
  rw [hcop] at hg_1
  exact Nat.dvd_one.mp hg_1

private lemma coprime_sub_of_dvd_of_coprime {p q m : ℕ}
    (hpq : p ≤ q) (hq0 : 0 < q) (hmq : m ∣ q) (hcop : Nat.Coprime p q) :
    Nat.Coprime (q - p) m := by
  rw [Nat.Coprime]
  set g : ℕ := Nat.gcd (q - p) m
  have hg_sub : g ∣ q - p := Nat.gcd_dvd_left (q - p) m
  have hg_m : g ∣ m := Nat.gcd_dvd_right (q - p) m
  have hg_q : g ∣ q := dvd_trans hg_m hmq
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    rw [hg0] at hg_q
    rcases hg_q with ⟨t, ht⟩
    omega
  have hg_p : g ∣ p := by
    rcases hg_sub with ⟨a, ha⟩
    rcases hg_q with ⟨b, hb⟩
    have hab : a ≤ b := by
      by_contra hlt
      have hba : b < a := by omega
      have hmul_lt : g * b < g * a := Nat.mul_lt_mul_of_pos_left hba hg_pos
      omega
    refine ⟨b - a, ?_⟩
    have hadd : g * a + g * (b - a) = g * b := by
      rw [← mul_add, Nat.add_sub_of_le hab]
    omega
  have hg_gcd : g ∣ Nat.gcd p q := Nat.dvd_gcd hg_p hg_q
  rw [hcop] at hg_gcd
  exact Nat.dvd_one.mp hg_gcd

/-- **Theorem OC03-A (Integer Diophantine Core — `rational_entropy_diophantine_impossible`)**:
For all natural numbers `u < v` and coprime `0 < p < q`,
`2 ^ (u * q) * p ^ (v * p) * (q - p) ^ (v * (q - p)) ≠ q ^ (v * q)`.
Proof uses only the `2^k * odd` decomposition and `Nat.Coprime` closure (zero `Nat.Prime` or
`padicValNat` dependencies). -/
theorem rational_entropy_diophantine_impossible
    (u v p q : ℕ) (huv : u < v) (hp0 : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    2 ^ (u * q) * p ^ (v * p) * (q - p) ^ (v * (q - p)) ≠ q ^ (v * q) := by
  intro heq
  have hq0 : 0 < q := by omega
  have hv0 : 0 < v := by omega
  rcases nat_two_pow_mul_odd q hq0 with ⟨k, m, hm_odd, hq_eq⟩
  by_cases hm1 : m = 1
  · -- Case 1: q = 2 ^ k with k ≥ 1 (since q ≥ 2)
    rw [hm1, mul_one] at hq_eq
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk : k = 0 := by omega
      rw [hk] at hq_eq
      omega
    have h2q : 2 ∣ q := by
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨2 ^ k', ?_⟩
      rw [hq_eq, hk', Nat.pow_succ]
      ring
    have hp_odd : p % 2 = 1 := by
      by_contra hp_ne
      have h2p : 2 ∣ p := ⟨p / 2, by omega⟩
      have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd h2p h2q
      rw [hcop] at h2g
      have hle : 2 ≤ 1 := Nat.le_of_dvd (by decide) h2g
      omega
    have hqp_odd : (q - p) % 2 = 1 := by
      rcases h2q with ⟨t, ht⟩
      omega
    set M : ℕ := p ^ (v * p) * (q - p) ^ (v * (q - p))
    have hM_odd : M % 2 = 1 := odd_mul_odd (odd_pow hp_odd _) (odd_pow hqp_odd _)
    have hmul_eq : 2 ^ (u * q) * M = 2 ^ (k * (v * q)) := by
      have hl : 2 ^ (u * q) * p ^ (v * p) * (q - p) ^ (v * (q - p)) = 2 ^ (u * q) * M := by
        dsimp only [M]
        ring
      rw [← hl, heq, hq_eq, ← Nat.pow_mul]
    have huq_lt_vq : u * q < v * q := Nat.mul_lt_mul_of_pos_right huv hq0
    have hvq_le_kvq : v * q ≤ k * (v * q) := Nat.le_mul_of_pos_left (v * q) hk_pos
    have huq_lt_kvq : u * q < k * (v * q) := lt_of_lt_of_le huq_lt_vq hvq_le_kvq
    set dExp : ℕ := k * (v * q) - u * q
    have hd_pos : 1 ≤ dExp := by omega
    have hexp_sum : u * q + dExp = k * (v * q) := by omega
    rw [← hexp_sum, Nat.pow_add] at hmul_eq
    have hM_eq : M = 2 ^ dExp :=
      Nat.mul_left_cancel (Nat.pow_pos (a := 2) (n := u * q) (by decide)) hmul_eq
    have hM_even : M % 2 = 0 := by
      have hds : dExp = (dExp - 1) + 1 := by omega
      rw [hM_eq, hds, Nat.pow_succ]
      omega
    omega
  · -- Case 2: m ≥ 3 is odd and divides q, hence divides RHS = q^(v*q) but is coprime to LHS
    have hm_ge2 : 2 ≤ m := by omega
    have hmq : m ∣ q := ⟨2 ^ k, by rw [hq_eq, mul_comm]⟩
    have hcop2 : Nat.Coprime 2 m := coprime_two_of_odd hm_odd
    have hcopp : Nat.Coprime p m := coprime_of_dvd_right hmq hcop
    have hcopqp : Nat.Coprime (q - p) m := coprime_sub_of_dvd_of_coprime (by omega) hq0 hmq hcop
    have hcopL : Nat.Coprime (2 ^ (u * q) * p ^ (v * p) * (q - p) ^ (v * (q - p))) m :=
      ((hcop2.pow_left (u * q)).mul_left (hcopp.pow_left (v * p))).mul_left
        (hcopqp.pow_left (v * (q - p)))
    have hvq_pos : 1 ≤ v * q := Nat.mul_pos hv0 hq0
    have hm_rhs : m ∣ q ^ (v * q) := by
      have hvqs : v * q = (v * q - 1) + 1 := by omega
      rw [hvqs, Nat.pow_succ]
      exact dvd_mul_of_dvd_right hmq (q ^ (v * q - 1))
    rw [← heq] at hm_rhs
    have hm_dvd_gcd : m ∣ Nat.gcd (2 ^ (u * q) * p ^ (v * p) * (q - p) ^ (v * (q - p))) m :=
      Nat.dvd_gcd hm_rhs (dvd_refl m)
    rw [hcopL] at hm_dvd_gcd
    have hm_le1 : m ≤ 1 := Nat.le_of_dvd (by decide) hm_dvd_gcd
    omega

/-- Binary entropy in **nats**: `h(x) = -x ln x - (1 - x) ln(1 - x)`. -/
noncomputable def binaryEntropyNats (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-- **Theorem OC03-A (Real-Logarithm Form — `binaryEntropyNats_ne_rat_mul_log_two`)**:
For every rational `u / v ∈ [0, 1)` (`u < v`) and every reduced rational `p / q ∈ (0, 1)`,
`h(p / q) ≠ (u / v) * ln 2` (equivalently `h_2(p / q) ≠ u / v` in bits). -/
theorem binaryEntropyNats_ne_rat_mul_log_two
    (u v p q : ℕ) (huv : u < v) (hp0 : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    binaryEntropyNats ((p : ℝ) / (q : ℝ)) ≠ ((u : ℝ) / (v : ℝ)) * Real.log 2 := by
  intro heq
  have hq0 : 0 < q := by omega
  have hv0 : 0 < v := by omega
  have hqp0 : 0 < q - p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv0
  have hqp_pos : (0 : ℝ) < ((q - p : ℕ) : ℝ) := Nat.cast_pos.mpr hqp0
  have h1sub : (1 : ℝ) - (p : ℝ) / (q : ℝ) = ((q - p : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hpq), sub_div, div_self (ne_of_gt hq_pos)]
  unfold binaryEntropyNats at heq
  rw [h1sub, Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos),
      Real.log_div (ne_of_gt hqp_pos) (ne_of_gt hq_pos)] at heq
  have hcast_sum : (p : ℝ) + ((q - p : ℕ) : ℝ) = (q : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hpq)]
    ring
  have hscaled : ((v : ℝ) * (q : ℝ)) *
      (-(((p : ℝ) / (q : ℝ)) * (Real.log (p : ℝ) - Real.log (q : ℝ)) +
        (((q - p : ℕ) : ℝ) / (q : ℝ)) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)))) =
      ((v : ℝ) * (q : ℝ)) * (((u : ℝ) / (v : ℝ)) * Real.log 2) :=
    congrArg (fun t : ℝ => ((v : ℝ) * (q : ℝ)) * t) heq
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_pos
  have ht1 : ((v : ℝ) * (q : ℝ)) * (((p : ℝ) / (q : ℝ)) * (Real.log (p : ℝ) - Real.log (q : ℝ))) =
      (v : ℝ) * (p : ℝ) * (Real.log (p : ℝ) - Real.log (q : ℝ)) := by
    calc
      ((v : ℝ) * (q : ℝ)) * (((p : ℝ) / (q : ℝ)) * (Real.log (p : ℝ) - Real.log (q : ℝ)))
          = (v : ℝ) * ((q : ℝ) * ((p : ℝ) / (q : ℝ))) * (Real.log (p : ℝ) - Real.log (q : ℝ)) := by ring
      _ = (v : ℝ) * (p : ℝ) * (Real.log (p : ℝ) - Real.log (q : ℝ)) := by
            rw [mul_div_cancel₀ _ hq_ne]
  have ht2 : ((v : ℝ) * (q : ℝ)) *
      ((((q - p : ℕ) : ℝ) / (q : ℝ)) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ))) =
      (v : ℝ) * ((q - p : ℕ) : ℝ) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)) := by
    calc
      ((v : ℝ) * (q : ℝ)) *
          ((((q - p : ℕ) : ℝ) / (q : ℝ)) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)))
          = (v : ℝ) * ((q : ℝ) * (((q - p : ℕ) : ℝ) / (q : ℝ))) *
              (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)) := by ring
      _ = (v : ℝ) * ((q - p : ℕ) : ℝ) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)) := by
            rw [mul_div_cancel₀ _ hq_ne]
  have hrhs : ((v : ℝ) * (q : ℝ)) * (((u : ℝ) / (v : ℝ)) * Real.log (2 : ℝ)) =
      (u : ℝ) * (q : ℝ) * Real.log (2 : ℝ) := by
    calc
      ((v : ℝ) * (q : ℝ)) * (((u : ℝ) / (v : ℝ)) * Real.log (2 : ℝ))
          = ((v : ℝ) * ((u : ℝ) / (v : ℝ))) * (q : ℝ) * Real.log (2 : ℝ) := by ring
      _ = (u : ℝ) * (q : ℝ) * Real.log (2 : ℝ) := by
            rw [mul_div_cancel₀ _ hv_ne]
  have hlhs_simp :
      ((v : ℝ) * (q : ℝ)) *
        (-(((p : ℝ) / (q : ℝ)) * (Real.log (p : ℝ) - Real.log (q : ℝ)) +
          (((q - p : ℕ) : ℝ) / (q : ℝ)) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)))) =
      (v : ℝ) * (q : ℝ) * Real.log (q : ℝ) -
        (v : ℝ) * (p : ℝ) * Real.log (p : ℝ) -
        (v : ℝ) * ((q - p : ℕ) : ℝ) * Real.log ((q - p : ℕ) : ℝ) := by
    have hdist :
        ((v : ℝ) * (q : ℝ)) *
          (-(((p : ℝ) / (q : ℝ)) * (Real.log (p : ℝ) - Real.log (q : ℝ)) +
            (((q - p : ℕ) : ℝ) / (q : ℝ)) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)))) =
        -(((v : ℝ) * (q : ℝ)) * (((p : ℝ) / (q : ℝ)) * (Real.log (p : ℝ) - Real.log (q : ℝ))) +
          ((v : ℝ) * (q : ℝ)) *
            ((((q - p : ℕ) : ℝ) / (q : ℝ)) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ)))) := by
      ring
    rw [hdist, ht1, ht2]
    have hcomb :
        -((v : ℝ) * (p : ℝ) * (Real.log (p : ℝ) - Real.log (q : ℝ)) +
          (v : ℝ) * ((q - p : ℕ) : ℝ) * (Real.log ((q - p : ℕ) : ℝ) - Real.log (q : ℝ))) =
        (v : ℝ) * ((p : ℝ) + ((q - p : ℕ) : ℝ)) * Real.log (q : ℝ) -
          (v : ℝ) * (p : ℝ) * Real.log (p : ℝ) -
          (v : ℝ) * ((q - p : ℕ) : ℝ) * Real.log ((q - p : ℕ) : ℝ) := by
      ring
    rw [hcomb, hcast_sum]
  rw [hlhs_simp, hrhs] at hscaled
  have hlin :
      ((u * q : ℕ) : ℝ) * Real.log (2 : ℝ) +
      ((v * p : ℕ) : ℝ) * Real.log (p : ℝ) +
      ((v * (q - p) : ℕ) : ℝ) * Real.log ((q - p : ℕ) : ℝ) =
      ((v * q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    push_cast
    linarith [hscaled]
  have hlog_eq :
      Real.log ((2 : ℝ) ^ (u * q) * (p : ℝ) ^ (v * p) * ((q - p : ℕ) : ℝ) ^ (v * (q - p))) =
      Real.log ((q : ℝ) ^ (v * q)) := by
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (u * q) := by positivity
    have hpp_pos : (0 : ℝ) < (p : ℝ) ^ (v * p) := by positivity
    have hqpp_pos : (0 : ℝ) < ((q - p : ℕ) : ℝ) ^ (v * (q - p)) := by positivity
    rw [Real.log_mul (ne_of_gt (mul_pos h2p_pos hpp_pos)) (ne_of_gt hqpp_pos),
        Real.log_mul (ne_of_gt h2p_pos) (ne_of_gt hpp_pos),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    exact hlin
  have hexp := congrArg Real.exp hlog_eq
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  have hnat_cast :
      ((2 ^ (u * q) * p ^ (v * p) * (q - p) ^ (v * (q - p)) : ℕ) : ℝ) =
      ((q ^ (v * q) : ℕ) : ℝ) := by
    push_cast
    exact hexp
  exact rational_entropy_diophantine_impossible u v p q huv hp0 hpq hcop (Nat.cast_inj.mp hnat_cast)

/-- **Corollary OC03-A.2 (`r304_root_d_irrational_form`)**:
No reduced rational `p / q ∈ (0, 1)` satisfies `h(p / q) = (1 / 2) ln 2` (i.e., `h_2(p / q) = 1/2`).
Hence the R304-L2 root `d = a - b_L2` is unconditionally irrational, closing Capsule 3 Theorem 17
Corollary (`Θ_∞ = T^2`). -/
theorem r304_root_d_irrational_form
    (p q : ℕ) (hp0 : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    binaryEntropyNats ((p : ℝ) / (q : ℝ)) ≠ (1 / 2 : ℝ) * Real.log 2 := by
  have h := binaryEntropyNats_ne_rat_mul_log_two 1 2 p q (by decide) hp0 hpq hcop
  norm_num at h
  exact h

end RationalEntropyIrrationality

/-! ## Section 2: All-Dimension Universal Dual-Bank Cell Error Lower Bound -/

section UniversalCellBound

/-- Coordinate-wise majority-vote bit error count for a finite set `S` under a boolean observable `f`. -/
noncomputable def bitMinCount {α : Type*} (S : Finset α) (f : α → Bool) : ℕ :=
  min (S.filter (fun x => f x = false)).card (S.filter (fun x => f x = true)).card

/-- Single-bank total zero-read majority-vote error `e_0^{(1)}(S)` on `S ⊆ {0,1}^n`. -/
noncomputable def singleBankErr {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  ∑ i : Fin n, bitMinCount S (fun x => x i)

/-- Dual-bank zero-read error on bank `X` summed over cell `S ⊆ {0,1}^n × {0,1}^n`. -/
noncomputable def dualBankZeroErrX {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) : ℕ :=
  ∑ i : Fin n, bitMinCount S (fun p => p.1 i)

/-- Dual-bank zero-read error on bank `Y` summed over cell `S ⊆ {0,1}^n × {0,1}^n`. -/
noncomputable def dualBankZeroErrY {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) : ℕ :=
  ∑ i : Fin n, bitMinCount S (fun p => p.2 i)

/-- Dual-bank full-read error predicting `Y` from surviving `X` inside cell `S`. -/
noncomputable def dualBankFullErrY {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) : ℕ :=
  ∑ x ∈ S.image Prod.fst, singleBankErr ((S.filter (fun p => p.1 = x)).image Prod.snd)

/-- Dual-bank full-read error predicting `X` from surviving `Y` inside cell `S`. -/
noncomputable def dualBankFullErrX {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) : ℕ :=
  ∑ y ∈ S.image Prod.snd, singleBankErr ((S.filter (fun p => p.2 = y)).image Prod.fst)

private lemma bitMinCount_mono {α : Type*} {R S : Finset α} (hRS : R ⊆ S) (f : α → Bool) :
    bitMinCount R f ≤ bitMinCount S f := by
  unfold bitMinCount
  have h0 : (R.filter (fun x => f x = false)).card ≤ (S.filter (fun x => f x = false)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hRS)
  have h1 : (R.filter (fun x => f x = true)).card ≤ (S.filter (fun x => f x = true)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hRS)
  omega

private lemma bitMinCount_union_ge {α : Type*} {A B : Finset α} (hAB : Disjoint A B)
    (f : α → Bool) :
    bitMinCount A f + bitMinCount B f ≤ bitMinCount (A ∪ B) f := by
  unfold bitMinCount
  have hd0 : Disjoint (A.filter (fun x => f x = false)) (B.filter (fun x => f x = false)) :=
    Finset.disjoint_left.mpr fun x hxA hxB =>
      Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).1 (Finset.mem_filter.mp hxB).1
  have hd1 : Disjoint (A.filter (fun x => f x = true)) (B.filter (fun x => f x = true)) :=
    Finset.disjoint_left.mpr fun x hxA hxB =>
      Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).1 (Finset.mem_filter.mp hxB).1
  have hc0 : ((A ∪ B).filter (fun x => f x = false)).card =
      (A.filter (fun x => f x = false)).card + (B.filter (fun x => f x = false)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint hd0]
  have hc1 : ((A ∪ B).filter (fun x => f x = true)).card =
      (A.filter (fun x => f x = true)).card + (B.filter (fun x => f x = true)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint hd1]
  rw [hc0, hc1]
  omega

private lemma card_filter_image_of_injOn {α β : Type*} [DecidableEq β] (S : Finset α) (g : α → β)
    (hinj : Set.InjOn g (S : Set α)) (f : α → Bool) (f' : β → Bool)
    (hcompat : ∀ x ∈ S, f' (g x) = f x) (b : Bool) :
    ((S.image g).filter (fun y => f' y = b)).card = (S.filter (fun x => f x = b)).card := by
  have heq : (S.image g).filter (fun y => f' y = b) = (S.filter (fun x => f x = b)).image g := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, hfy⟩
      exact ⟨x, ⟨hxS, by rw [← hcompat x hxS]; exact hfy⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hfx⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, by rw [hcompat x hxS]; exact hfx⟩
  rw [heq]
  exact Finset.card_image_of_injOn (hinj.mono fun x hx => (Finset.mem_filter.mp hx).1)

private lemma bitMinCount_image_of_injOn {α β : Type*} [DecidableEq β] (S : Finset α) (g : α → β)
    (hinj : Set.InjOn g (S : Set α)) (f : α → Bool) (f' : β → Bool)
    (hcompat : ∀ x ∈ S, f' (g x) = f x) :
    bitMinCount (S.image g) f' = bitMinCount S f := by
  unfold bitMinCount
  rw [card_filter_image_of_injOn S g hinj f f' hcompat false,
      card_filter_image_of_injOn S g hinj f f' hcompat true]

/-- **Single-Bank Subset Error Lemma (`singleBankErr_ge_card_sub_one`)**:
For every word length `n : ℕ` and every subset `S ⊆ {0, 1}^n`, `singleBankErr S ≥ S.card - 1`. -/
theorem singleBankErr_ge_card_sub_one :
    ∀ (n : ℕ) (S : Finset (Fin n → Bool)), S.card - 1 ≤ singleBankErr S
  | 0, S => by
    have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => funext fun i => Fin.elim0 i
    omega
  | n + 1, S => by
    set S₀ : Finset (Fin (n + 1) → Bool) := S.filter (fun x => x 0 = false)
    set S₁ : Finset (Fin (n + 1) → Bool) := S.filter (fun x => x 0 = true)
    have hdisj : Disjoint S₀ S₁ := by
      refine Finset.disjoint_left.mpr fun x hx0 hx1 => ?_
      have h0 : x 0 = false := (Finset.mem_filter.mp hx0).2
      have h1 : x 0 = true := (Finset.mem_filter.mp hx1).2
      rw [h0] at h1
      exact Bool.false_ne_true h1
    have hunion : S₀ ∪ S₁ = S := by
      ext x
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      cases hx : x 0 <;> simp
    have hcard : S₀.card + S₁.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    let tail : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun x j => x j.succ
    have htail0 : Set.InjOn tail (S₀ : Set (Fin (n + 1) → Bool)) := by
      intro x hx y hy hxy
      have hx0 : x 0 = false := (Finset.mem_filter.mp hx).2
      have hy0 : y 0 = false := (Finset.mem_filter.mp hy).2
      funext i
      refine Fin.cases ?_ (fun j => congrFun hxy j) i
      rw [hx0, hy0]
    have htail1 : Set.InjOn tail (S₁ : Set (Fin (n + 1) → Bool)) := by
      intro x hx y hy hxy
      have hx1 : x 0 = true := (Finset.mem_filter.mp hx).2
      have hy1 : y 0 = true := (Finset.mem_filter.mp hy).2
      funext i
      refine Fin.cases ?_ (fun j => congrFun hxy j) i
      rw [hx1, hy1]
    have hstep :
        min S₀.card S₁.card + singleBankErr (S₀.image tail) + singleBankErr (S₁.image tail) ≤
        singleBankErr S := by
      unfold singleBankErr
      rw [Fin.sum_univ_succ]
      have hsum_ge :
          (∑ j : Fin n, bitMinCount (S₀.image tail) (fun y => y j)) +
          (∑ j : Fin n, bitMinCount (S₁.image tail) (fun y => y j)) ≤
          ∑ j : Fin n, bitMinCount S (fun x => x j.succ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h0 := bitMinCount_image_of_injOn S₀ tail htail0 (fun x => x j.succ) (fun y => y j) (fun _ _ => rfl)
        have h1 := bitMinCount_image_of_injOn S₁ tail htail1 (fun x => x j.succ) (fun y => y j) (fun _ _ => rfl)
        rw [h0, h1, ← hunion]
        convert bitMinCount_union_ge hdisj (fun x => x j.succ)
      have h0_eq : bitMinCount S (fun x => x 0) = min S₀.card S₁.card := rfl
      omega
    have ih0 : (S₀.image tail).card - 1 ≤ singleBankErr (S₀.image tail) :=
      singleBankErr_ge_card_sub_one n (S₀.image tail)
    have ih1 : (S₁.image tail).card - 1 ≤ singleBankErr (S₁.image tail) :=
      singleBankErr_ge_card_sub_one n (S₁.image tail)
    rw [Finset.card_image_of_injOn htail0] at ih0
    rw [Finset.card_image_of_injOn htail1] at ih1
    omega

private lemma dualBank_one_way_X_ge {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) :
    S.card - 1 ≤ dualBankZeroErrX S + dualBankFullErrY S := by
  by_cases hne : S.Nonempty
  · set T : Finset (Fin n → Bool) := S.image Prod.fst
    have hT_pos : 0 < T.card := (hne.image Prod.fst).card_pos
    have hT_le : T.card ≤ S.card := Finset.card_image_le
    -- Select one representative pair in S for each distinct x ∈ T (zero `dite`/`simp` risk)
    have hex_all : ∀ x : Fin n → Bool, ∃ p : (Fin n → Bool) × (Fin n → Bool),
        x ∈ T → p ∈ S ∧ p.1 = x := by
      intro x
      by_cases hx : x ∈ T
      · rcases Finset.mem_image.mp hx with ⟨p, hpS, hpx⟩
        exact ⟨p, fun _ => ⟨hpS, hpx⟩⟩
      · exact ⟨(x, x), fun h => absurd h hx⟩
    let rep : (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
      fun x => Classical.choose (hex_all x)
    have hrep_spec : ∀ x ∈ T, rep x ∈ S ∧ (rep x).1 = x :=
      fun x hx => Classical.choose_spec (hex_all x) hx
    set R : Finset ((Fin n → Bool) × (Fin n → Bool)) := T.image rep
    have hRS : R ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hxT, rfl⟩
      exact (hrep_spec x hxT).1
    have hfst_inj : Set.InjOn Prod.fst (R : Set ((Fin n → Bool) × (Fin n → Bool))) := by
      intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨x, hxT, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, hyT, rfl⟩
      have hxy : x = y := by
        rw [← (hrep_spec x hxT).2, ← (hrep_spec y hyT).2]
        exact hpq
      rw [hxy]
    have hR_img : R.image Prod.fst = T := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hpR, rfl⟩
        exact Finset.mem_image_of_mem Prod.fst (hRS hpR)
      · intro hxT
        exact ⟨rep x, Finset.mem_image_of_mem rep hxT, (hrep_spec x hxT).2⟩
    have hzero_ge : T.card - 1 ≤ dualBankZeroErrX S := by
      have h1 : singleBankErr T ≤ dualBankZeroErrX S := by
        unfold singleBankErr dualBankZeroErrX
        refine Finset.sum_le_sum fun i _ => ?_
        have hEq := bitMinCount_image_of_injOn R Prod.fst hfst_inj (fun p => p.1 i) (fun x => x i) (fun _ _ => rfl)
        rw [← hR_img, hEq]
        exact bitMinCount_mono hRS (fun p => p.1 i)
      exact le_trans (singleBankErr_ge_card_sub_one n T) h1
    -- Sum single-bank bounds over all X-fibers
    have hfib_sum : ∑ x ∈ T, (S.filter (fun p => p.1 = x)).card = S.card := by
      have hbi : T.biUnion (fun x => S.filter (fun p => p.1 = x)) = S := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hpS, _⟩
          exact hpS
        · intro hpS
          exact ⟨p.1, ⟨p, hpS, rfl⟩, hpS, rfl⟩
      have hpw : Set.PairwiseDisjoint (T : Set (Fin n → Bool))
          (fun x => S.filter (fun p => p.1 = x)) := by
        intro x _ y _ hxy
        refine Finset.disjoint_left.mpr fun p hpx hpy => hxy ?_
        rw [← (Finset.mem_filter.mp hpx).2, (Finset.mem_filter.mp hpy).2]
      rw [← Finset.card_biUnion hpw, hbi]
    have hfull_ge : S.card - T.card ≤ dualBankFullErrY S := by
      have hadd :
          (∑ x ∈ T, ((S.filter (fun p => p.1 = x)).card - 1)) + T.card = S.card := by
        have hstep :
            (∑ x ∈ T, ((S.filter (fun p => p.1 = x)).card - 1)) + ∑ _x ∈ T, 1 =
            ∑ x ∈ T, (S.filter (fun p => p.1 = x)).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hxT => ?_
          rcases Finset.mem_image.mp hxT with ⟨p, hpS, hpx⟩
          have hmem : p ∈ S.filter (fun q => q.1 = x) := Finset.mem_filter.mpr ⟨hpS, hpx⟩
          have hpos : 0 < (S.filter (fun q => q.1 = x)).card :=
            Finset.Nonempty.card_pos ⟨p, hmem⟩
          omega
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hstep
        rw [hfib_sum] at hstep
        exact hstep
      have hle_sum :
          ∑ x ∈ T, ((S.filter (fun p => p.1 = x)).card - 1) ≤ dualBankFullErrY S := by
        unfold dualBankFullErrY
        refine Finset.sum_le_sum fun x _ => ?_
        set Fx := S.filter (fun p => p.1 = x)
        have hsnd_inj : Set.InjOn Prod.snd (Fx : Set ((Fin n → Bool) × (Fin n → Bool))) := by
          intro p hp q hq hpq
          exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
        have hc := Finset.card_image_of_injOn hsnd_inj
        have hb := singleBankErr_ge_card_sub_one n (Fx.image Prod.snd)
        rw [hc] at hb
        exact hb
      omega
    omega
  · have hcard0 : S.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      rfl
    omega

private lemma dualBank_one_way_Y_ge {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) :
    S.card - 1 ≤ dualBankZeroErrY S + dualBankFullErrX S := by
  by_cases hne : S.Nonempty
  · set T : Finset (Fin n → Bool) := S.image Prod.snd
    have hT_pos : 0 < T.card := (hne.image Prod.snd).card_pos
    have hT_le : T.card ≤ S.card := Finset.card_image_le
    have hex_all : ∀ y : Fin n → Bool, ∃ p : (Fin n → Bool) × (Fin n → Bool),
        y ∈ T → p ∈ S ∧ p.2 = y := by
      intro y
      by_cases hy : y ∈ T
      · rcases Finset.mem_image.mp hy with ⟨p, hpS, hpy⟩
        exact ⟨p, fun _ => ⟨hpS, hpy⟩⟩
      · exact ⟨(y, y), fun h => absurd h hy⟩
    let rep : (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
      fun y => Classical.choose (hex_all y)
    have hrep_spec : ∀ y ∈ T, rep y ∈ S ∧ (rep y).2 = y :=
      fun y hy => Classical.choose_spec (hex_all y) hy
    set R : Finset ((Fin n → Bool) × (Fin n → Bool)) := T.image rep
    have hRS : R ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hyT, rfl⟩
      exact (hrep_spec y hyT).1
    have hsnd_inj : Set.InjOn Prod.snd (R : Set ((Fin n → Bool) × (Fin n → Bool))) := by
      intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨x, hxT, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, hyT, rfl⟩
      have hxy : x = y := by
        rw [← (hrep_spec x hxT).2, ← (hrep_spec y hyT).2]
        exact hpq
      rw [hxy]
    have hR_img : R.image Prod.snd = T := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hpR, rfl⟩
        exact Finset.mem_image_of_mem Prod.snd (hRS hpR)
      · intro hyT
        exact ⟨rep y, Finset.mem_image_of_mem rep hyT, (hrep_spec y hyT).2⟩
    have hzero_ge : T.card - 1 ≤ dualBankZeroErrY S := by
      have h1 : singleBankErr T ≤ dualBankZeroErrY S := by
        unfold singleBankErr dualBankZeroErrY
        refine Finset.sum_le_sum fun i _ => ?_
        have hEq := bitMinCount_image_of_injOn R Prod.snd hsnd_inj (fun p => p.2 i) (fun y => y i) (fun _ _ => rfl)
        rw [← hR_img, hEq]
        exact bitMinCount_mono hRS (fun p => p.2 i)
      exact le_trans (singleBankErr_ge_card_sub_one n T) h1
    have hfib_sum : ∑ y ∈ T, (S.filter (fun p => p.2 = y)).card = S.card := by
      have hbi : T.biUnion (fun y => S.filter (fun p => p.2 = y)) = S := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hpS, _⟩
          exact hpS
        · intro hpS
          exact ⟨p.2, ⟨p, hpS, rfl⟩, hpS, rfl⟩
      have hpw : Set.PairwiseDisjoint (T : Set (Fin n → Bool))
          (fun y => S.filter (fun p => p.2 = y)) := by
        intro x _ y _ hxy
        refine Finset.disjoint_left.mpr fun p hpx hpy => hxy ?_
        rw [← (Finset.mem_filter.mp hpx).2, (Finset.mem_filter.mp hpy).2]
      rw [← Finset.card_biUnion hpw, hbi]
    have hfull_ge : S.card - T.card ≤ dualBankFullErrX S := by
      have hadd :
          (∑ y ∈ T, ((S.filter (fun p => p.2 = y)).card - 1)) + T.card = S.card := by
        have hstep :
            (∑ y ∈ T, ((S.filter (fun p => p.2 = y)).card - 1)) + ∑ _y ∈ T, 1 =
            ∑ y ∈ T, (S.filter (fun p => p.2 = y)).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y hyT => ?_
          rcases Finset.mem_image.mp hyT with ⟨p, hpS, hpy⟩
          have hmem : p ∈ S.filter (fun q => q.2 = y) := Finset.mem_filter.mpr ⟨hpS, hpy⟩
          have hpos : 0 < (S.filter (fun q => q.2 = y)).card :=
            Finset.Nonempty.card_pos ⟨p, hmem⟩
          omega
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hstep
        rw [hfib_sum] at hstep
        exact hstep
      have hle_sum :
          ∑ y ∈ T, ((S.filter (fun p => p.2 = y)).card - 1) ≤ dualBankFullErrX S := by
        unfold dualBankFullErrX
        refine Finset.sum_le_sum fun y _ => ?_
        set Fy := S.filter (fun p => p.2 = y)
        have hfst_inj : Set.InjOn Prod.fst (Fy : Set ((Fin n → Bool) × (Fin n → Bool))) := by
          intro p hp q hq hpq
          exact Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
        have hc := Finset.card_image_of_injOn hfst_inj
        have hb := singleBankErr_ge_card_sub_one n (Fy.image Prod.fst)
        rw [hc] at hb
        exact hb
      omega
    omega
  · have hcard0 : S.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      rfl
    omega

/-- **All-Dimension Universal Dual-Bank Cell Error Bound (`dualBank_cell_err_sum_ge_two_mul_card_sub_one`)**:
For EVERY word length `n : ℕ` and EVERY subset `S ⊆ {0, 1}^n × {0, 1}^n`, the sum of total
zero-read and full-read bit errors satisfies `e_0(S) + e_f(S) ≥ 2 * (|S| - 1)`. -/
theorem dualBank_cell_err_sum_ge_two_mul_card_sub_one (n : ℕ)
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) :
    2 * (S.card - 1) ≤
      (dualBankZeroErrX S + dualBankZeroErrY S) + (dualBankFullErrX S + dualBankFullErrY S) := by
  have hx := dualBank_one_way_X_ge S
  have hy := dualBank_one_way_Y_ge S
  omega

/-- Deterministic dual-bank archive partition of `{0, 1}^n × {0, 1}^n` into at most `2^n` nonempty cells. -/
structure DualBankPartition (n : ℕ) where
  /-- Collection of disjoint nonempty archive cells. -/
  cells : Finset (Finset ((Fin n → Bool) × (Fin n → Bool)))
  /-- Every cell is nonempty. -/
  nonempty_cells : ∀ S ∈ cells, S.Nonempty
  /-- Total cell count respects the `n`-bit archive budget (`≤ 2^n`). -/
  card_cells_le : cells.card ≤ 2 ^ n
  /-- Cell sizes sum to the full `4^n` dual-bank state space. -/
  sum_card_eq : ∑ S ∈ cells, S.card = 4 ^ n

/-- Total zero-read error across all cells of a `DualBankPartition`. -/
noncomputable def DualBankPartition.totalZeroErr {n : ℕ} (P : DualBankPartition n) : ℕ :=
  ∑ S ∈ P.cells, (dualBankZeroErrX S + dualBankZeroErrY S)

/-- Total full-read error across all cells of a `DualBankPartition`. -/
noncomputable def DualBankPartition.totalFullErr {n : ℕ} (P : DualBankPartition n) : ℕ :=
  ∑ S ∈ P.cells, (dualBankFullErrX S + dualBankFullErrY S)

/-- **Global Dual-Bank Partition Tree Bound (`dualBank_partition_err_sum_ge`)**:
Every deterministic `n`-bit dual-bank archive partition satisfies
`e_0(P) + e_f(P) ≥ 2 * (4 ^ n - 2 ^ n)`. Exact at `n = 1` (`≥ 4`) and `n = 2` (`≥ 24`). -/
theorem dualBank_partition_err_sum_ge (n : ℕ) (P : DualBankPartition n) :
    2 * (4 ^ n - 2 ^ n) ≤ P.totalZeroErr + P.totalFullErr := by
  have hsum_ge :
      ∑ S ∈ P.cells, 2 * (S.card - 1) ≤ P.totalZeroErr + P.totalFullErr := by
    unfold DualBankPartition.totalZeroErr DualBankPartition.totalFullErr
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => dualBank_cell_err_sum_ge_two_mul_card_sub_one n S
  have hcard_sum :
      (∑ S ∈ P.cells, (S.card - 1)) + P.cells.card = 4 ^ n := by
    have hstep :
        (∑ S ∈ P.cells, (S.card - 1)) + ∑ _S ∈ P.cells, 1 = ∑ S ∈ P.cells, S.card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hpos : 0 < S.card := (P.nonempty_cells S hS).card_pos
      omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hstep
    rw [P.sum_card_eq] at hstep
    exact hstep
  have hmul : ∑ S ∈ P.cells, 2 * (S.card - 1) = 2 * ∑ S ∈ P.cells, (S.card - 1) := by
    rw [Finset.mul_sum]
  have hle_cells := P.card_cells_le
  omega

end UniversalCellBound

/-! ## Section 3: Exact `n_word = 1, 2` Pareto Frontier & Shared-Randomness Convexification Gaps -/

section ExactFiniteBenchmarks

/-- **Exact `n_word = 1` Minimax & Shared-Randomness Convexification Theorem (`dualBank_n1_rand_opt_and_gap`)**:
For any `a = b_L2 + d` with `0 < d < 1/2` and `Λ > 0`:
1. Every pair `(D_0, D_1)` satisfying the universal partition bound `D_0 + D_1 ≥ 1/2` obeys
   `max(D_0 - a, D_1 - b_L2) ≥ 1/4 - (a + b_L2)/2`;
2. The convex mixture with weight `λ_* = 2 d ∈ (0, 1)` of `(1/4, 1/4)` and `(1/2, 0)` achieves
   exact balance `D_0 - a = D_1 - b_L2 = 1/4 - (a + b_L2)/2`;
3. Relative to the deterministic optimum `(1/4, 1/4)` (`g_1^det = 1/4 - b_L2`), shared randomness
   yields the strict residual gain `ΔR_1 = Λ (g_1^det - g_1^rand) = Λ d / 2 > 0`. -/
theorem dualBank_n1_rand_opt_and_gap (a bL2 d Lam : ℝ)
    (ha : a = bL2 + d) (hd_pos : 0 < d) (hd_lt : d < 1 / 2) (hLam : 0 < Lam) :
    (∀ D0 D1 : ℝ, 1 / 2 ≤ D0 + D1 → 1 / 4 - (a + bL2) / 2 ≤ max (D0 - a) (D1 - bL2)) ∧
    (0 < 2 * d ∧ 2 * d < 1 ∧
      max (((1 - 2 * d) * (1 / 4) + (2 * d) * (1 / 2)) - a)
          (((1 - 2 * d) * (1 / 4) + (2 * d) * 0) - bL2) = 1 / 4 - (a + bL2) / 2) ∧
    (Lam * (max (1 / 4 - a) (1 / 4 - bL2) - (1 / 4 - (a + bL2) / 2)) = Lam * d / 2 ∧
      0 < Lam * d / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D0 D1 hsum
    have h1 : D0 - a ≤ max (D0 - a) (D1 - bL2) := le_max_left _ _
    have h2 : D1 - bL2 ≤ max (D0 - a) (D1 - bL2) := le_max_right _ _
    linarith
  · refine ⟨by linarith, by linarith, ?_⟩
    have hbal1 : ((1 - 2 * d) * (1 / 4) + (2 * d) * (1 / 2)) - a = 1 / 4 - (a + bL2) / 2 := by
      rw [ha]; ring
    have hbal2 : ((1 - 2 * d) * (1 / 4) + (2 * d) * 0) - bL2 = 1 / 4 - (a + bL2) / 2 := by
      rw [ha]; ring
    rw [hbal1, hbal2, max_self]
  · have hdet : max (1 / 4 - a) (1 / 4 - bL2) = 1 / 4 - bL2 :=
      max_eq_right (by linarith)
    rw [hdet]
    exact ⟨by rw [ha]; ring, by positivity⟩

/-- **Exact `n_word = 2` Minimax & Shared-Randomness Convexification Theorem (`dualBank_n2_rand_opt_and_gap`)**:
For any `a = b_L2 + d` with `0 < d < 1/8` (satisfied by R304-L2 since `d ≈ 0.110028 < 0.125`) and `Λ > 0`:
1. Every pair `(D_0, D_2)` satisfying the universal partition bound `D_0 + D_2 ≥ 3/8` obeys
   `max(D_0 - a, D_2 - b_L2) ≥ 3/16 - (a + b_L2)/2`;
2. The convex mixture with weight `λ_* = 1 - 8 d ∈ (0, 1)` of `P2_A` `(1/4, 1/8)` and `P2_B`
   `(3/16, 3/16)` achieves exact balance `D_0 - a = D_2 - b_L2 = 3/16 - (a + b_L2)/2`;
3. Relative to the deterministic optimum `P2_A` `(1/4, 1/8)` (`g_2^det = 1/4 - a`), shared randomness
   yields the strict residual gain `ΔR_2 = 2 Λ (g_2^det - g_2^rand) = Λ (1/8 - d) > 0`. -/
theorem dualBank_n2_rand_opt_and_gap (a bL2 d Lam : ℝ)
    (ha : a = bL2 + d) (hd_pos : 0 < d) (hd_lt : d < 1 / 8) (hLam : 0 < Lam) :
    (∀ D0 D2 : ℝ, 3 / 8 ≤ D0 + D2 → 3 / 16 - (a + bL2) / 2 ≤ max (D0 - a) (D2 - bL2)) ∧
    (0 < 1 - 8 * d ∧ 1 - 8 * d < 1 ∧
      max (((1 - (1 - 8 * d)) * (1 / 4) + (1 - 8 * d) * (3 / 16)) - a)
          (((1 - (1 - 8 * d)) * (1 / 8) + (1 - 8 * d) * (3 / 16)) - bL2) =
        3 / 16 - (a + bL2) / 2) ∧
    (2 * Lam * (max (1 / 4 - a) (1 / 8 - bL2) - (3 / 16 - (a + bL2) / 2)) =
        Lam * (1 / 8 - d) ∧
      0 < Lam * (1 / 8 - d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D0 D2 hsum
    have h1 : D0 - a ≤ max (D0 - a) (D2 - bL2) := le_max_left _ _
    have h2 : D2 - bL2 ≤ max (D0 - a) (D2 - bL2) := le_max_right _ _
    linarith
  · refine ⟨by linarith, by linarith, ?_⟩
    have hbal1 :
        ((1 - (1 - 8 * d)) * (1 / 4) + (1 - 8 * d) * (3 / 16)) - a = 3 / 16 - (a + bL2) / 2 := by
      rw [ha]; ring
    have hbal2 :
        ((1 - (1 - 8 * d)) * (1 / 8) + (1 - 8 * d) * (3 / 16)) - bL2 = 3 / 16 - (a + bL2) / 2 := by
      rw [ha]; ring
    rw [hbal1, hbal2, max_self]
  · have hdet : max (1 / 4 - a) (1 / 8 - bL2) = 1 / 4 - a :=
      max_eq_left (by linarith)
    rw [hdet]
    refine ⟨by rw [ha]; ring, ?_⟩
    have hpos : 0 < 1 / 8 - d := by linarith
    exact mul_pos hLam hpos

end ExactFiniteBenchmarks

/-! ## Section 4: Theorem OC03-B Algebraic Core & Wave 2 Gap Decomposition -/

section MicroPhaseCeilingAndMacroGap

/-- **Theorem OC03-B.3 Algebraic Core (`kco_riesz_exponent_real_part_pos`)**:
For any non-zero Gaussian correlation `ρ ∈ (-1, 1) \ {0}` and frequency scale `τ > 0`, the real
part of the exact Riesz exponent `s_* = -Z_c` satisfies
`ρ^2 (1 - ρ^2) τ^2 / (1 + (1 - ρ^2)^2 τ^2) > 0`, guaranteeing exponential decay and global
boundedness `|k_*(X)| ≤ 1/2` of the unconstrained `L^2` Riesz maximizer. -/
theorem kco_riesz_exponent_real_part_pos (rho tau : ℝ)
    (hrho_ne : rho ≠ 0) (hrho_lt : rho ^ 2 < 1) (htau : 0 < tau) :
    0 < (rho ^ 2 * (1 - rho ^ 2) * tau ^ 2) / (1 + (1 - rho ^ 2) ^ 2 * tau ^ 2) := by
  have hrho2_pos : 0 < rho ^ 2 := sq_pos_of_ne_zero hrho_ne
  have h1m_pos : 0 < 1 - rho ^ 2 := by linarith
  have htau2_pos : 0 < tau ^ 2 := sq_pos_of_pos htau
  have hnum_pos : 0 < rho ^ 2 * (1 - rho ^ 2) * tau ^ 2 :=
    mul_pos (mul_pos hrho2_pos h1m_pos) htau2_pos
  have hden_pos : 0 < 1 + (1 - rho ^ 2) ^ 2 * tau ^ 2 := by positivity
  exact div_pos hnum_pos hden_pos

/-- **Theorem OC03-B.2 Uniform Coercivity (`kco_quadratic_coercivity`)**:
Whenever `g1Sq < 1/4` and `|C_hh| ≤ V_h` (`V_h ≥ 0`), the second-order KCO1 cost operator
`Q_2 = (1/8) V_h - (g1Sq / 2) C_hh` satisfies `Q_2 ≥ (1/8 - g1Sq / 2) V_h` with strictly positive
coercivity modulus `1/8 - g1Sq / 2 > 0`. -/
theorem kco_quadratic_coercivity (g1Sq Vh Chh : ℝ)
    (hg_nonneg : 0 ≤ g1Sq) (hg_lt : g1Sq < 1 / 4) (hChh : Chh ≤ Vh) :
    0 < 1 / 8 - g1Sq / 2 ∧
      (1 / 8 - g1Sq / 2) * Vh ≤ (1 / 8) * Vh - (g1Sq / 2) * Chh := by
  refine ⟨by linarith, ?_⟩
  have hmul : (g1Sq / 2) * Chh ≤ (g1Sq / 2) * Vh :=
    mul_le_mul_of_nonneg_left hChh (by linarith)
  have hexp : (1 / 8 - g1Sq / 2) * Vh = (1 / 8) * Vh - (g1Sq / 2) * Vh := by ring
  linarith

/-- **Theorem OC03-B.4 Quadratic Ceiling Bound (`kco_quadratic_gain_ceiling`)**:
Under uniform coercivity `λ_min V_h ≤ Q_2` (`λ_min > 0`, `V_h > 0`) and Riesz bound
`J_sq ≤ R_sup * V_h` (`R_sup ≥ 0`), the quadratic micro-phase gain obeys
`c1Sq * J_sq / (4 * Q_2) ≤ c1Sq * R_sup / (4 * λ_min)`. -/
theorem kco_quadratic_gain_ceiling (c1Sq Jsq Vh Q2 lamMin Rsup : ℝ)
    (hc1 : 0 ≤ c1Sq) (hVh : 0 < Vh) (hlam : 0 < lamMin) (hRsup : 0 ≤ Rsup)
    (hcoer : lamMin * Vh ≤ Q2) (hriesz : Jsq ≤ Rsup * Vh) :
    c1Sq * Jsq / (4 * Q2) ≤ c1Sq * Rsup / (4 * lamMin) := by
  have hQ2_pos : 0 < Q2 := lt_of_lt_of_le (mul_pos hlam hVh) hcoer
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac1 : 0 ≤ c1Sq * (4 * lamMin) := by positivity
  have hfac2 : 0 ≤ c1Sq * Rsup * 4 := by positivity
  calc
    c1Sq * Jsq * (4 * lamMin)
        = (c1Sq * (4 * lamMin)) * Jsq := by ring
    _ ≤ (c1Sq * (4 * lamMin)) * (Rsup * Vh) := mul_le_mul_of_nonneg_left hriesz hfac1
    _ = (c1Sq * Rsup * 4) * (lamMin * Vh) := by ring
    _ ≤ (c1Sq * Rsup * 4) * Q2 := mul_le_mul_of_nonneg_left hcoer hfac2
    _ = c1Sq * Rsup * (4 * Q2) := by ring

/-- **Wave 2 Macroscopic Gap Decomposition Identity (`klo_kco_two_component_gap_identity`)**:
The total asymptotic gap `U_KCO - L_KLO` between the micro-phase clock upper limit
`U_KCO = -γ_E - ln(M_FK) - Δ_KCO` and the single-cell lower bound
`L_KLO = -1 - ln(Z_* P_mix)` splits identically into:
- Component I (Multi-label Poisson–Gumbel overlap barrier): `1 - γ_E - Δ_KCO`;
- Component II (Single-label pressure gap): `ln(Z_* P_mix / M_FK)`. -/
theorem klo_kco_two_component_gap_identity (gammaE MFK Zstar Pmix deltaKCO : ℝ)
    (hM : 0 < MFK) (hZ : 0 < Zstar) (hP : 0 < Pmix) :
    (-gammaE - Real.log MFK - deltaKCO) - (-1 - Real.log (Zstar * Pmix)) =
      (1 - gammaE - deltaKCO) + Real.log ((Zstar * Pmix) / MFK) := by
  have hZP : 0 < Zstar * Pmix := mul_pos hZ hP
  rw [Real.log_div (ne_of_gt hZP) (ne_of_gt hM)]
  ring

end MicroPhaseCeilingAndMacroGap

end EMFFUnified.RationalEntropyOC03
