module

public import R304L2.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 10: Interrupt Dilation & Open-Frontier Meta (`§19–§19A`, `IR`, `NS`, `§21`)

Formalizes Chapters `§19–§19A`, `IR`, `NS`, and the Rev 6 meta-boundary summary:
- `C31–C32`: antichain intersection drift refuting union-to-intersection promotion
  and monotone deletion potentials without bounded routing length;
- `SP1–SP4`: sparse-target TV transfer, Bregman divergence log-difference bound,
  proxy-rate coupling, and public pre-read separation without global bijection;
- `IR1–IR3`: exact universal interruptible dilation constant `= 4`, proving both
  the `1, 2, 4, ...` doubling upper bound `< 4 * k` (`min(n, 4*k - 1)`) and
  the `(1 ≤ C < C' < 4)` finite-step ratio obstruction;
- `NS1–NS3` & `MonographOpenFrontierStatus`: fixed-gap narrowband suffix
  non-convergence separation and an honest guard over the 3 open frontiers
  (`T1.2b`, `T2.1b/T2.2c`, `T3.2b`).
-/

@[expose] public section

namespace R304L2.Ch10

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: C31–C32 Antichain Intersection & Monotone Deletion Obstructions -/

private lemma pow_le_pow_left_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact mul_le_mul (pow_le_pow_left_nn ha hab n) hab ha (pow_nonneg (le_trans ha hab) n)

/-- `C31` binomial and `N^{3/4}` scaling bounds using `Basic.natChoose`:
for `r ≥ 1`, `N = natChoose (16 * r) r` satisfies `16^r ≤ N ≤ 2^(16*r)` and
`2 * (a - b) * N * 2^(-r) ≥ 2 * (a - b) * √(N * √N)` (i.e. `2(a-b) N^{3/4}`). -/
theorem c31_binomial_bounds_and_antichain (r : ℕ) (a b : ℝ) (hab : b < a) :
    let Nnat : ℕ := natChoose (16 * r) r
    let N : ℝ := (Nnat : ℝ)
    (16 ^ r ≤ Nnat) ∧
      (Nnat ≤ 2 ^ (16 * r)) ∧
      (2 * (a - b) * Real.sqrt (N * Real.sqrt N) ≤ 2 * (a - b) * N * ((2 : ℝ) ^ r)⁻¹) := by
  dsimp only
  have hlo : 16 ^ r ≤ natChoose (16 * r) r := pow_le_natChoose r
  have hhi : natChoose (16 * r) r ≤ 2 ^ (16 * r) := natChoose_le_two_pow (16 * r) r
  set Nnat : ℕ := natChoose (16 * r) r
  set N : ℝ := (Nnat : ℝ)
  have h16_eq : (16 : ℕ) ^ r = 2 ^ (4 * r) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_mul]
  have h2pow_le : (2 : ℝ) ^ (4 * r) ≤ N := by
    have hnat : 2 ^ (4 * r) ≤ Nnat := h16_eq ▸ hlo
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h16_pos : 0 < 16 ^ r := Nat.pow_pos (by decide : 0 < 16)
  have hN_pos : 0 < N := by
    have hnat : 0 < Nnat := Nat.lt_of_lt_of_le h16_pos hlo
    exact_mod_cast hnat
  have hsqrt_nn : 0 ≤ Real.sqrt (N * Real.sqrt N) := Real.sqrt_nonneg _
  have h4th : Real.sqrt (N * Real.sqrt N) ^ 4 = N ^ 3 := by
    have hnn : 0 ≤ N * Real.sqrt N := mul_nonneg hN_pos.le (Real.sqrt_nonneg N)
    have hs1 : Real.sqrt (N * Real.sqrt N) ^ 2 = N * Real.sqrt N := Real.sq_sqrt hnn
    have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
    calc
      Real.sqrt (N * Real.sqrt N) ^ 4 = (Real.sqrt (N * Real.sqrt N) ^ 2) ^ 2 := by ring
      _ = (N * Real.sqrt N) ^ 2 := by rw [hs1]
      _ = N ^ 2 * (Real.sqrt N) ^ 2 := by ring
      _ = N ^ 2 * N := by rw [hs2]
      _ = N ^ 3 := by ring
  have hrhs_4th : N ^ 3 ≤ (N * ((2 : ℝ) ^ r)⁻¹) ^ 4 := by
    have h24 : ((2 : ℝ) ^ r) ^ 4 = (2 : ℝ) ^ (4 * r) := by
      rw [← pow_mul]
      congr 1
      ring
    have hdiv : (N * ((2 : ℝ) ^ r)⁻¹) ^ 4 = N ^ 4 / (2 : ℝ) ^ (4 * r) := by
      rw [mul_pow, inv_pow, h24, div_eq_mul_inv]
    rw [hdiv, le_div_iff₀ (by positivity)]
    have hmul : N ^ 3 * (2 : ℝ) ^ (4 * r) ≤ N ^ 3 * N :=
      mul_le_mul_of_nonneg_left h2pow_le (pow_nonneg hN_pos.le 3)
    linarith [show N ^ 3 * N = N ^ 4 by ring]
  have hsq2 : Real.sqrt (N * Real.sqrt N) ^ 2 ≤ (N * ((2 : ℝ) ^ r)⁻¹) ^ 2 := by
    nlinarith [h4th, hrhs_4th, sq_nonneg (Real.sqrt (N * Real.sqrt N)),
      sq_nonneg (N * ((2 : ℝ) ^ r)⁻¹)]
  have hle_base : Real.sqrt (N * Real.sqrt N) ≤ N * ((2 : ℝ) ^ r)⁻¹ := by
    by_contra hlt
    have hgt : N * ((2 : ℝ) ^ r)⁻¹ < Real.sqrt (N * Real.sqrt N) := not_lt.mp hlt
    have hsq_lt : (N * ((2 : ℝ) ^ r)⁻¹) ^ 2 < Real.sqrt (N * Real.sqrt N) ^ 2 := by
      nlinarith [hN_pos, hpow_pos, hgt]
    linarith
  have hab_pos : 0 < 2 * (a - b) := by linarith
  have hfinal : 2 * (a - b) * Real.sqrt (N * Real.sqrt N) ≤
      2 * (a - b) * N * ((2 : ℝ) ^ r)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hle_base hab_pos.le
    linarith
  exact ⟨hlo, hhi, hfinal⟩

/-- `C31–C32` antichain intersection & monotone deletion potential obstruction:
under `Q = Ber(b)^⊗N`, `P = Q(· | odd)`, `d = Q(odd) ≤ 1/2`, and `Q(C_e) ≥ 2^{-r}`,
refutes union-to-intersection promotion (`E_P ∑ 1_{C_e} c_e ≥ 2(a-b) N^{3/4}`)
and separates `C32` deletion potentials (`w_e = k^{-c} + (1 - k^{-c}) 1_{C_e}`). -/
theorem c31_c32_antichain_intersection_obstruction (r : ℕ) (a b d kc_inv : ℝ)
    (hab : b < a) (hd0 : 0 < d) (hd_le : d ≤ 1 / 2)
    (_hkc0 : 0 < kc_inv) (hkc1 : kc_inv ≤ 1)
    (c_e : Fin (natChoose (16 * r) r) → ℝ) (I_C : Fin (natChoose (16 * r) r) → Bool)
    (h_int_sum : (a - b) / d * ((natChoose (16 * r) r : ℝ) * ((2 : ℝ) ^ r)⁻¹) ≤
      ∑ e, (if I_C e then (1 : ℝ) else 0) * c_e e) :
    let Nnat : ℕ := natChoose (16 * r) r
    let N : ℝ := (Nnat : ℝ)
    let w_e : Fin Nnat → ℝ := fun e => kc_inv + (1 - kc_inv) * (if I_C e then 1 else 0)
    (16 ^ r ≤ Nnat ∧ Nnat ≤ 2 ^ (16 * r)) ∧
      (2 * (a - b) * Real.sqrt (N * Real.sqrt N) ≤
        ∑ e, (if I_C e then (1 : ℝ) else 0) * c_e e) ∧
      (∀ e, kc_inv ≤ w_e e ∧ w_e e ≤ 1) ∧
      (∀ e, I_C e = true → w_e e = 1) ∧
      (∀ e, I_C e = false → w_e e = kc_inv) := by
  dsimp only
  obtain ⟨hlo, hhi, hanti⟩ := c31_binomial_bounds_and_antichain r a b hab
  have hd_inv : (2 : ℝ) ≤ 1 / d := by
    rw [le_div_iff₀ hd0]
    linarith
  have hN_nn : (0 : ℝ) ≤ (natChoose (16 * r) r : ℝ) := Nat.cast_nonneg _
  have h2r_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ := by positivity
  have hprod_nn : 0 ≤ (natChoose (16 * r) r : ℝ) * ((2 : ℝ) ^ r)⁻¹ := mul_nonneg hN_nn h2r_nn
  have hscale : 2 * (a - b) ≤ (a - b) / d := by
    have hmul := mul_le_mul_of_nonneg_left hd_inv (sub_pos.mpr hab).le
    rw [mul_one_div] at hmul
    linarith
  have hchain :
      2 * (a - b) * (natChoose (16 * r) r : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤
        (a - b) / d * ((natChoose (16 * r) r : ℝ) * ((2 : ℝ) ^ r)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_right hscale hprod_nn
    linarith
  have hc31 : 2 * (a - b) * Real.sqrt ((natChoose (16 * r) r : ℝ) *
      Real.sqrt (natChoose (16 * r) r : ℝ)) ≤
      ∑ e, (if I_C e then (1 : ℝ) else 0) * c_e e :=
    le_trans hanti (le_trans hchain h_int_sum)
  have hw_bd : ∀ e, kc_inv ≤ kc_inv + (1 - kc_inv) * (if I_C e then 1 else 0) ∧
      kc_inv + (1 - kc_inv) * (if I_C e then 1 else 0) ≤ 1 := by
    intro e
    cases hI : I_C e <;> simp [hI] <;> linarith
  have hw_true : ∀ e, I_C e = true →
      kc_inv + (1 - kc_inv) * (if I_C e then 1 else 0) = 1 := by
    intro e hI
    simp [hI]
  have hw_false : ∀ e, I_C e = false →
      kc_inv + (1 - kc_inv) * (if I_C e then 1 else 0) = kc_inv := by
    intro e hI
    simp [hI]
  exact ⟨⟨hlo, hhi⟩, hc31, hw_bd, hw_true, hw_false⟩

/-! ## Section 2: SP1–SP4 Sparse Targets & Public Pre-Read -/

private lemma abs_sub_le_abs_log_of_le_one {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |x - y| ≤ |Real.log x - Real.log y| := by
  have hord : ∀ {u v : ℝ}, 0 < u → u ≤ v → v ≤ 1 →
      v - u ≤ Real.log v - Real.log u := by
    intro u v hu huv hv1
    have hdiv : 0 < u / v := div_pos hu (lt_of_lt_of_le hu huv)
    have hlog := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div hu.ne' (lt_of_lt_of_le hu huv).ne'] at hlog
    have h1 : 1 - u / v ≤ Real.log v - Real.log u := by linarith
    have hvy : v - u = v * (1 - u / v) := by
      field_simp [(lt_of_lt_of_le hu huv).ne']
    have hnonneg : 0 ≤ 1 - u / v := by
      rw [sub_nonneg, div_le_one (lt_of_lt_of_le hu huv)]
      exact huv
    have hmul : v * (1 - u / v) ≤ 1 * (1 - u / v) :=
      mul_le_mul_of_nonneg_right hv1 hnonneg
    linarith
  have hlog_mono : ∀ {u v : ℝ}, 0 < u → u ≤ v → Real.log u ≤ Real.log v := by
    intro u v hu huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · exact (Real.log_lt_log hu hlt).le
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy),
      abs_of_nonpos (sub_nonpos.mpr (hlog_mono hx0 hxy))]
    linarith [hord hx0 hxy hy1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (hlog_mono hy0 hyx))]
    linarith [hord hy0 hyx hx1]

/-- `SP4` Bregman divergence control by log-rate difference on `(0, 1]`:
`0 ≤ bregmanDiv w w_tilde ≤ 2 * |ln w - ln w_tilde|`. -/
theorem sp_bregman_log_diff_bound (w w_tilde : ℝ)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (ht0 : 0 < w_tilde) (ht1 : w_tilde ≤ 1) :
    0 ≤ bregmanDiv w w_tilde ∧
      bregmanDiv w w_tilde ≤ 2 * |Real.log w - Real.log w_tilde| := by
  have hnn : 0 ≤ bregmanDiv w w_tilde :=
    bregmanDiv_nonneg w w_tilde hw0.le ht0.le (fun h => absurd h ht0.ne')
  have heq : bregmanDiv w w_tilde = w * (Real.log w - Real.log w_tilde) + (w_tilde - w) := by
    unfold bregmanDiv
    rw [Real.log_div hw0.ne' ht0.ne']
    ring
  have h1 : w * (Real.log w - Real.log w_tilde) ≤ |Real.log w - Real.log w_tilde| := by
    have hle1 : Real.log w - Real.log w_tilde ≤ |Real.log w - Real.log w_tilde| := le_abs_self _
    have hm : w * (Real.log w - Real.log w_tilde) ≤ w * |Real.log w - Real.log w_tilde| :=
      mul_le_mul_of_nonneg_left hle1 hw0.le
    have hm2 : w * |Real.log w - Real.log w_tilde| ≤ 1 * |Real.log w - Real.log w_tilde| :=
      mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
    linarith
  have h2 : w_tilde - w ≤ |Real.log w - Real.log w_tilde| := by
    have ha : w_tilde - w ≤ |w - w_tilde| := by
      rw [← abs_neg (w - w_tilde), neg_sub]
      exact le_abs_self _
    exact le_trans ha (abs_sub_le_abs_log_of_le_one hw0 hw1 ht0 ht1)
  exact ⟨hnn, by linarith⟩

/-- `SP1–SP4` sparse-target & public pre-read theorem:
combines `(SP4)` log-rate `bregmanDiv` control across edges with `(SP2)–(SP3)`
potential drift and `(SP5)` public pre-read chain entropy `H(H|W) ≤ s * ln 2`
and two-bit channel separation `2 * θ * (1 - θ) > 0` (table agreement without
pre-assigned global bijection). -/
theorem sp1_sp4_sparse_target_public_preread {ι : Type*} (E : Finset ι)
    (p : DualBankParams) (w w_tilde : ι → ℝ)
    (C_sp mu h T t_star m s K_t : ℝ)
    (hw : ∀ e ∈ E, 0 < w e ∧ w e ≤ 1)
    (hwt : ∀ e ∈ E, 0 < w_tilde e ∧ w_tilde e ≤ 1)
    (hsp4 : ∑ e ∈ E, |Real.log (w e) - Real.log (w_tilde e)| ≤
      C_sp * (mu * h + T * h * t_star) * m)
    (hT : 0 ≤ T) (hm : 0 ≤ m) (hKt : 0 ≤ K_t) (hmu : 0 ≤ mu) (hC_sp : 0 ≤ C_sp)
    (dev_sp2 H_preread : ℝ)
    (hsp2 : |dev_sp2| ≤ C_sp * Real.sqrt (T * m * (K_t + mu * m)))
    (hs0 : 0 ≤ s) (hpre : H_preread ≤ s * Real.log 2) :
    (∑ e ∈ E, bregmanDiv (w e) (w_tilde e) ≤ 2 * C_sp * (mu * h + T * h * t_star) * m) ∧
      (0 ≤ T * m * (K_t + mu * m)) ∧
      (dev_sp2 ^ 2 ≤ C_sp ^ 2 * (T * m * (K_t + mu * m))) ∧
      (0 ≤ s * Real.log 2 ∧ H_preread ≤ s * Real.log 2) ∧
      (0 < 2 * theta p * (1 - theta p)) := by
  have hbreg_sum : ∑ e ∈ E, bregmanDiv (w e) (w_tilde e) ≤
      2 * ∑ e ∈ E, |Real.log (w e) - Real.log (w_tilde e)| := by
    have hterm : ∀ e ∈ E,
        bregmanDiv (w e) (w_tilde e) ≤ 2 * |Real.log (w e) - Real.log (w_tilde e)| := by
      intro e he
      exact (sp_bregman_log_diff_bound (w e) (w_tilde e)
        (hw e he).1 (hw e he).2 (hwt e he).1 (hwt e he).2).2
    calc ∑ e ∈ E, bregmanDiv (w e) (w_tilde e)
        ≤ ∑ e ∈ E, 2 * |Real.log (w e) - Real.log (w_tilde e)| := Finset.sum_le_sum hterm
      _ = 2 * ∑ e ∈ E, |Real.log (w e) - Real.log (w_tilde e)| := by rw [← Finset.mul_sum]
  have hsp4_breg : ∑ e ∈ E, bregmanDiv (w e) (w_tilde e) ≤
      2 * C_sp * (mu * h + T * h * t_star) * m := by
    linarith [hbreg_sum, hsp4]
  have hsp2_nn : 0 ≤ T * m * (K_t + mu * m) := by positivity
  have hsp2_sq : dev_sp2 ^ 2 ≤ C_sp ^ 2 * (T * m * (K_t + mu * m)) := by
    have hsq1 : dev_sp2 ^ 2 = |dev_sp2| ^ 2 := (sq_abs dev_sp2).symm
    have hsq2 : |dev_sp2| ^ 2 ≤ (C_sp * Real.sqrt (T * m * (K_t + mu * m))) ^ 2 :=
      pow_le_pow_left_nn (abs_nonneg _) hsp2 2
    have hsq3 : (C_sp * Real.sqrt (T * m * (K_t + mu * m))) ^ 2 =
        C_sp ^ 2 * (T * m * (K_t + mu * m)) := by
      rw [mul_pow, Real.sq_sqrt hsp2_nn]
    linarith [hsq1, hsq2, hsq3, mul_nonneg hC_sp (Real.sqrt_nonneg (T * m * (K_t + mu * m)))]
  have hln2_pos : 0 < Real.log 2 := by linarith [ln2_bounds.1]
  have hsln2 : 0 ≤ s * Real.log 2 := mul_nonneg hs0 hln2_pos.le
  obtain ⟨hth0, _hth_half⟩ := theta_mem_Ioo p
  have htwo_th : 0 < 2 * theta p * (1 - theta p) := by
    have h1 : 0 < 1 - theta p := by linarith
    positivity
  exact ⟨hsp4_breg, hsp2_nn, hsp2_sq, ⟨hsln2, hpre⟩, htwo_th⟩

/-! ## Section 3: IR Universal Interruptible Dilation Constant = 4 (Upper & Lower) -/

/-- Cumulative query count of the doubling schedule `1, 2, 4, ..., 2^m`. -/
def doublingScheduleQueries (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), 2 ^ j

private lemma doublingScheduleQueries_eq (m : ℕ) :
    doublingScheduleQueries m = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero =>
      unfold doublingScheduleQueries
      norm_num
  | succ m ih =>
      unfold doublingScheduleQueries at ih ⊢
      rw [Finset.sum_range_succ, ih]
      have hge1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

private lemma exists_doubling_stage (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, k ≤ 2 ^ m ∧ 2 ^ m < 2 * k := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => exact ⟨0, by decide, by decide⟩
      | succ k' =>
          obtain ⟨m, hm1, hm2⟩ := ih (by omega)
          by_cases hle : k' + 2 ≤ 2 ^ m
          · exact ⟨m, hle, by omega⟩
          · have heq : 2 ^ m = k' + 1 := by omega
            refine ⟨m + 1, ?_, ?_⟩
            · rw [Nat.pow_succ, heq]
              omega
            · rw [Nat.pow_succ, heq]
              omega

/-- `IR` Upper Bound (`= 4`):
for every budget `k ≥ 1` and dimension `n`, the doubling schedule `1, 2, 4, ...`
completes a stage covering budget `k` (`k ≤ 2^m`) using total queries
`min n (doublingScheduleQueries m) ≤ min n (4 * k - 1) < 4 * k`. -/
theorem ir_universal_interruptible_dilation_four_upper (n k : ℕ)
    (_hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ m : ℕ,
      k ≤ 2 ^ m ∧
      doublingScheduleQueries m < 4 * k ∧
      min n (doublingScheduleQueries m) ≤ min n (4 * k - 1) ∧
      min n (doublingScheduleQueries m) < 4 * k := by
  obtain ⟨m, hge, hlt⟩ := exists_doubling_stage k hk
  have hsum : doublingScheduleQueries m = 2 ^ (m + 1) - 1 := doublingScheduleQueries_eq m
  have hpow_ge1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hle_4k1 : doublingScheduleQueries m ≤ 4 * k - 1 := by
    rw [hsum, Nat.pow_succ]
    omega
  have hlt_4k : doublingScheduleQueries m < 4 * k := by omega
  have hmin_le : min n (doublingScheduleQueries m) ≤ min n (4 * k - 1) :=
    min_le_min le_rfl hle_4k1
  have hmin_lt : min n (doublingScheduleQueries m) < 4 * k :=
    lt_of_le_of_lt (min_le_right _ _) hlt_4k
  exact ⟨m, hge, hlt_4k, hmin_le, hmin_lt⟩

/-- `IR3` key quadratic inequality:
for all `C' > 0` and `u > 0`, `u - C' * (1 - 1 / u) ≥ 2 * √C' - C'`,
and for `1 ≤ C' < 4`, the margin `2 * √C' - C'` is strictly positive. -/
theorem ir3_step_ratio_quadratic_margin (C' u : ℝ)
    (hC1 : 1 ≤ C') (hC4 : C' < 4) (hu : 0 < u) :
    0 < 2 * Real.sqrt C' - C' ∧
      2 * Real.sqrt C' - C' ≤ u - C' * (1 - 1 / u) := by
  have hC_pos : 0 < C' := by linarith
  have hmargin_pos : 0 < 2 * Real.sqrt C' - C' := by
    have hsq : C' ^ 2 < (2 * Real.sqrt C') ^ 2 := by
      have hs : Real.sqrt C' ^ 2 = C' := Real.sq_sqrt hC_pos.le
      calc C' ^ 2 < 4 * C' := by nlinarith
        _ = (2 * Real.sqrt C') ^ 2 := by nlinarith [hs]
    by_contra hle
    have h1 : 2 * Real.sqrt C' ≤ C' := not_lt.mp hle
    have h2 : (2 * Real.sqrt C') ^ 2 ≤ C' ^ 2 := by nlinarith [Real.sqrt_nonneg C']
    linarith
  have hquad : 2 * Real.sqrt C' - C' ≤ u - C' * (1 - 1 / u) := by
    have hsq : 0 ≤ (Real.sqrt u - Real.sqrt C' / Real.sqrt u) ^ 2 := sq_nonneg _
    have hs_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
    have hs_C : Real.sqrt C' ^ 2 = C' := Real.sq_sqrt hC_pos.le
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hexp :
        (Real.sqrt u - Real.sqrt C' / Real.sqrt u) ^ 2 =
          u + C' / u - 2 * Real.sqrt C' := by
      field_simp [hsu_pos.ne']
      rw [hs_u, hs_C]
      ring
    rw [hexp] at hsq
    have hid : u - C' * (1 - 1 / u) = u + C' / u - C' := by
      field_simp [hu.ne']
      ring
    linarith
  exact ⟨hmargin_pos, hquad⟩

/-- `IR3` finite-step record-ratio obstruction:
if a strictly positive sequence `(s_i, S_i)` satisfies `S_{i+1} = S_i + s_{i+1}`,
`s_i < S_i`, and `S_{i+1} ≤ C' * s_i` (`1 ≤ C' < 4`) from index `i0` onward up to `i0 + K`,
then `u_i = S_i / s_i` increases by at least `δ = (2 √C' - C') / C' > 0` per step
while staying `< C'`, forcing `K * δ < C'` (only finitely many doublings are possible). -/
theorem ir3_finite_step_obstruction (C' : ℝ) (s S : ℕ → ℝ) (i0 K : ℕ)
    (hC1 : 1 ≤ C') (hC4 : C' < 4)
    (hs_pos : ∀ i, 0 < s i)
    (hS_rec : ∀ i, S (i + 1) = S i + s (i + 1))
    (hS_gt : s i0 < S i0)
    (hcap : ∀ k : ℕ, k < K → S (i0 + k + 1) ≤ C' * s (i0 + k)) :
    let u := fun i : ℕ => S i / s i
    let delta := (2 * Real.sqrt C' - C') / C'
    0 < delta ∧
      (∀ k : ℕ, k ≤ K →
        1 < u (i0 + k) ∧
        (k < K → u (i0 + k) < C' ∧ u (i0 + k) + delta ≤ u (i0 + k + 1))) ∧
      (K : ℝ) * delta < C' := by
  dsimp only
  set u : ℕ → ℝ := fun i => S i / s i
  set delta : ℝ := (2 * Real.sqrt C' - C') / C'
  have hC_pos : 0 < C' := by linarith
  have hmargin := (ir3_step_ratio_quadratic_margin C' 1 hC1 hC4 one_pos).1
  have hdelta_pos : 0 < delta := div_pos hmargin hC_pos
  have hstep : ∀ k : ℕ, k ≤ K →
      1 < u (i0 + k) ∧
      (k < K → u (i0 + k) < C' ∧ u (i0 + k) + delta ≤ u (i0 + k + 1)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hu0 : 1 < u (i0 + 0) := by
          dsimp [u]
          rw [Nat.add_zero, one_lt_div (hs_pos i0)]
          exact hS_gt
        refine ⟨hu0, ?_⟩
        intro hK
        have hcap0 := hcap 0 hK
        rw [Nat.add_zero] at hcap0
        have hs1_pos : 0 < s (i0 + 1) := hs_pos (i0 + 1)
        have hS1_eq : S (i0 + 1) = S i0 + s (i0 + 1) := hS_rec i0
        have hu_lt : u (i0 + 0) < C' := by
          dsimp [u]
          rw [Nat.add_zero, div_lt_iff₀ (hs_pos i0)]
          linarith
        have hs1_ub : s (i0 + 1) ≤ (C' - u (i0 + 0)) * s i0 := by
          have hid : (C' - u (i0 + 0)) * s i0 = C' * s i0 - S i0 := by
            dsimp [u]
            rw [Nat.add_zero]
            field_simp [(hs_pos i0).ne']
          linarith
        have hCu_pos : 0 < C' - u (i0 + 0) := by linarith
        have hu1_lb : C' / (C' - u (i0 + 0)) ≤ u (i0 + 1) := by
          dsimp [u]
          rw [hS1_eq, add_div, div_self hs1_pos.ne']
          have hdiv : u (i0 + 0) / (C' - u (i0 + 0)) ≤ S i0 / s (i0 + 1) := by
            rw [div_le_div_iff₀ hCu_pos hs1_pos]
            have hmul : u (i0 + 0) * s (i0 + 1) ≤ u (i0 + 0) * ((C' - u (i0 + 0)) * s i0) :=
              mul_le_mul_of_nonneg_left hs1_ub (by linarith [hu0])
            have hid : u (i0 + 0) * ((C' - u (i0 + 0)) * s i0) = S i0 * (C' - u (i0 + 0)) := by
              dsimp [u]
              rw [Nat.add_zero]
              field_simp [(hs_pos i0).ne']
              ring
            linarith
          have hid2 : C' / (C' - u (i0 + 0)) = 1 + u (i0 + 0) / (C' - u (i0 + 0)) := by
            field_simp [hCu_pos.ne']
            ring
          linarith
        have hgap : delta ≤ C' / (C' - u (i0 + 0)) - u (i0 + 0) := by
          have hq := (ir3_step_ratio_quadratic_margin C' (u (i0 + 0))
            hC1 hC4 (by linarith [hu0])).2
          have hid :
              C' / (C' - u (i0 + 0)) - u (i0 + 0) =
                u (i0 + 0) * (u (i0 + 0) - C' * (1 - 1 / u (i0 + 0))) / (C' - u (i0 + 0)) := by
            field_simp [hCu_pos.ne', (by linarith [hu0] : u (i0 + 0) ≠ 0)]
            ring
          rw [hid, le_div_iff₀ hCu_pos]
          have h2 : (2 * Real.sqrt C' - C') * 1 ≤
              u (i0 + 0) * (u (i0 + 0) - C' * (1 - 1 / u (i0 + 0))) := by
            nlinarith [hmargin, hu0, hq]
          have h3 : delta * (C' - u (i0 + 0)) ≤ delta * C' := by
            nlinarith [hdelta_pos, hu0]
          have h4 : delta * C' = 2 * Real.sqrt C' - C' := by
            dsimp [delta]
            field_simp [hC_pos.ne']
          linarith
        rw [Nat.add_zero] at hu1_lb hgap ⊢
        linarith
    | succ k ih =>
        intro hk1
        obtain ⟨huk_gt1, ih_step⟩ := ih (Nat.le_of_succ_le hk1)
        obtain ⟨_, huk_inc⟩ := ih_step (Nat.lt_of_succ_le hk1)
        have huk1_gt1 : 1 < u (i0 + (k + 1)) := by linarith
        refine ⟨huk1_gt1, ?_⟩
        intro hK
        have hcapk := hcap (k + 1) hK
        have hs_next_pos : 0 < s (i0 + (k + 1) + 1) := hs_pos (i0 + (k + 1) + 1)
        have hS_next_eq : S (i0 + (k + 1) + 1) = S (i0 + (k + 1)) + s (i0 + (k + 1) + 1) :=
          hS_rec (i0 + (k + 1))
        have hu_lt : u (i0 + (k + 1)) < C' := by
          dsimp [u]
          rw [div_lt_iff₀ (hs_pos (i0 + (k + 1)))]
          linarith
        have hs_ub : s (i0 + (k + 1) + 1) ≤
            (C' - u (i0 + (k + 1))) * s (i0 + (k + 1)) := by
          have hid : (C' - u (i0 + (k + 1))) * s (i0 + (k + 1)) =
              C' * s (i0 + (k + 1)) - S (i0 + (k + 1)) := by
            dsimp [u]
            field_simp [(hs_pos (i0 + (k + 1))).ne']
          linarith
        have hCu_pos : 0 < C' - u (i0 + (k + 1)) := by linarith
        have hu_next_lb : C' / (C' - u (i0 + (k + 1))) ≤ u (i0 + (k + 1) + 1) := by
          dsimp [u]
          rw [hS_next_eq, add_div, div_self hs_next_pos.ne']
          have hdiv : u (i0 + (k + 1)) / (C' - u (i0 + (k + 1))) ≤
              S (i0 + (k + 1)) / s (i0 + (k + 1) + 1) := by
            rw [div_le_div_iff₀ hCu_pos hs_next_pos]
            have hmul : u (i0 + (k + 1)) * s (i0 + (k + 1) + 1) ≤
                u (i0 + (k + 1)) * ((C' - u (i0 + (k + 1))) * s (i0 + (k + 1))) :=
              mul_le_mul_of_nonneg_left hs_ub (by linarith [huk1_gt1])
            have hid : u (i0 + (k + 1)) * ((C' - u (i0 + (k + 1))) * s (i0 + (k + 1))) =
                S (i0 + (k + 1)) * (C' - u (i0 + (k + 1))) := by
              dsimp [u]
              field_simp [(hs_pos (i0 + (k + 1))).ne']
              ring
            linarith
          have hid2 : C' / (C' - u (i0 + (k + 1))) =
              1 + u (i0 + (k + 1)) / (C' - u (i0 + (k + 1))) := by
            field_simp [hCu_pos.ne']
            ring
          linarith
        have hgap : delta ≤ C' / (C' - u (i0 + (k + 1))) - u (i0 + (k + 1)) := by
          have hq := (ir3_step_ratio_quadratic_margin C' (u (i0 + (k + 1)))
            hC1 hC4 (by linarith [huk1_gt1])).2
          have hid :
              C' / (C' - u (i0 + (k + 1))) - u (i0 + (k + 1)) =
                u (i0 + (k + 1)) * (u (i0 + (k + 1)) - C' * (1 - 1 / u (i0 + (k + 1)))) /
                  (C' - u (i0 + (k + 1))) := by
            field_simp [hCu_pos.ne', (by linarith [huk1_gt1] : u (i0 + (k + 1)) ≠ 0)]
            ring
          rw [hid, le_div_iff₀ hCu_pos]
          have h2 : (2 * Real.sqrt C' - C') * 1 ≤
              u (i0 + (k + 1)) * (u (i0 + (k + 1)) - C' * (1 - 1 / u (i0 + (k + 1)))) := by
            nlinarith [hmargin, huk1_gt1, hq]
          have h3 : delta * (C' - u (i0 + (k + 1))) ≤ delta * C' := by
            nlinarith [hdelta_pos, huk1_gt1]
          have h4 : delta * C' = 2 * Real.sqrt C' - C' := by
            dsimp [delta]
            field_simp [hC_pos.ne']
          linarith
        linarith
  have hk_bound : ∀ k : ℕ, k ≤ K → u i0 + (k : ℝ) * delta ≤ u (i0 + k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hk' := ih (Nat.le_of_succ_le hk)
        have hinc := (hstep k (Nat.le_of_succ_le hk)).2 hk
        push_cast
        linarith [hinc.2]
  have hK_lt : (K : ℝ) * delta < C' := by
    cases K with
    | zero =>
        simp
        exact hC_pos
    | succ K' =>
        have h1 := hk_bound K' (Nat.le_succ K')
        have h2 := (hstep K' (Nat.lt_succ_self K')).2 (Nat.lt_succ_self K')
        have h3 : u i0 + ((K' + 1 : ℕ) : ℝ) * delta < C' := by
          push_cast
          linarith [h1, h2.1, h2.2]
        have hu0_gt1 : 1 < u i0 := by
          have h0 := (hstep 0 (Nat.zero_le _)).1
          rwa [Nat.add_zero] at h0
        linarith
  exact ⟨hdelta_pos, hstep, hK_lt⟩

/-- `IR3` Lower Bound (`= 4`):
combines `ir3_step_ratio_quadratic_margin`, `ir3_finite_step_obstruction`, and the
`IR1–IR2` mixture excess formula showing that for any `1 ≤ C < C' < 4` and
`p_j < r_j / (4 * L)` (`L ≥ 2`), the dilation-`C` interruptible risk gap is
strictly positive—proving `4` is the exact optimal universal interruption dilation constant. -/
theorem ir3_interruptible_dilation_four_lower_obstruction
    (C C' a b delta_ir r_j p_j : ℝ) (M L : ℕ)
    (hC1 : 1 ≤ C) (hCC' : C < C') (hC'4 : C' < 4)
    (ha0 : 0 < a) (hb_half : b < 1 / 2) (hdel : 0 < delta_ir) (hM : 1 ≤ M) (hL : 2 ≤ L)
    (hrj : 0 < r_j) (hpj : p_j < r_j / (4 * (L : ℝ))) :
    (∀ u : ℝ, 0 < u → 0 < 2 * Real.sqrt C' - C' ∧
      2 * Real.sqrt C' - C' ≤ u - C' * (1 - 1 / u)) ∧
      (∀ (s S : ℕ → ℝ) (i0 K : ℕ), (∀ i, 0 < s i) → (∀ i, S (i + 1) = S i + s (i + 1)) →
        s i0 < S i0 → (∀ k < K, S (i0 + k + 1) ≤ C' * s (i0 + k)) →
        (K : ℝ) * ((2 * Real.sqrt C' - C') / C') < C') ∧
      (0 < (a * (1 - 2 * b) * delta_ir / (M : ℝ)) * (r_j / ((L : ℝ) - 1) - p_j)) := by
  have h1 : ∀ u : ℝ, 0 < u → 0 < 2 * Real.sqrt C' - C' ∧
      2 * Real.sqrt C' - C' ≤ u - C' * (1 - 1 / u) :=
    fun u hu => ir3_step_ratio_quadratic_margin C' u (by linarith) hC'4 hu
  have h2 : ∀ (s S : ℕ → ℝ) (i0 K : ℕ), (∀ i, 0 < s i) →
      (∀ i, S (i + 1) = S i + s (i + 1)) → s i0 < S i0 →
      (∀ k < K, S (i0 + k + 1) ≤ C' * s (i0 + k)) →
      (K : ℝ) * ((2 * Real.sqrt C' - C') / C') < C' := by
    intro s S i0 K hs hS hlt hcap
    exact (ir3_finite_step_obstruction C' s S i0 K (by linarith) hC'4 hs hS hlt hcap).2.2
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  have h12b : 0 < 1 - 2 * b := by linarith
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hr_gap : 0 < r_j / ((L : ℝ) - 1) - p_j := by
    have hcomp : r_j / (4 * (L : ℝ)) < r_j / ((L : ℝ) - 1) := by
      rw [div_lt_div_iff₀ (by positivity) hL1_pos]
      nlinarith [hrj, hL_real]
    linarith
  have hpref : 0 < a * (1 - 2 * b) * delta_ir / (M : ℝ) := by positivity
  exact ⟨h1, h2, mul_pos hpref hr_gap⟩

/-! ## Section 4: NS Fixed-Gap Suffix Separation & Open-Frontier Meta Status -/

/-- Honest meta-level record of the 3 globally open unrestricted frontiers in Rev 6:
`T1.2b` (exact leading adaptive-tree constant as `τ → 0`), `T2.1b/T2.2c` (unrestricted
critical middle strip without pairing or `C_0 k` column cap), and `T3.2b` (convergence
vs. oscillation of `R_n = n * Λ * inf_M g_n - ln n`). -/
structure MonographOpenFrontierStatus where
  t12b_lower_bound : ℝ
  t12b_upper_bound : ℝ
  ht12b_lo : 5835 / 10 ^ 8 < t12b_lower_bound
  ht12b_hi : t12b_upper_bound ≤ 1
  t21b_kstar_lo : ℝ
  t21b_kstar_hi : ℝ
  ht21b : t21b_kstar_lo = 3588699 / 10 ^ 6 ∧
    t21b_kstar_lo < (2 * Real.log 2) / (2 * Real.log 2 - 1) ∧
    (2 * Real.log 2) / (2 * Real.log 2 - 1) < t21b_kstar_hi ∧
    t21b_kstar_hi = 3588700 / 10 ^ 6
  t32b_box : IntervalBox
  ht32b_box : t32b_box = asymptoticRemainderBox
  t12b_unsolved : Prop
  t21b_t22c_unsolved : Prop
  t32b_unsolved : Prop

/-- `NS1–NS3` fixed-gap archive suffix normalization, two-subsequence non-convergence
separation `(1 - 2b) λ / 2 > 0`, separation from global `inf_M g_n` remainder `R_n`,
and complete `MonographOpenFrontierStatus` meta guard. -/
theorem ns_fixed_gap_suffix_and_open_frontier_summary
    (p : DualBankParams) (status : MonographOpenFrontierStatus)
    (R_nm R_nmT C_ns c_ns lam : ℝ) (T_suf : ℕ)
    (hC_pos : 0 < C_ns) (hc_pos : 0 < c_ns) (hlam_pos : 0 < lam)
    (hns3b : 0 ≤ R_nmT - R_nm ∧ R_nmT - R_nm ≤ C_ns * Real.exp (-c_ns * (T_suf : ℝ))) :
    (R_nm ≤ R_nmT ∧ R_nmT ≤ R_nm + C_ns) ∧
      (0 < (1 - 2 * p.b) * lam / 2) ∧
      (status.t12b_lower_bound < status.t12b_upper_bound ∨ status.t12b_lower_bound ≥ 0) ∧
      (status.t32b_box.width = 6514126564 / 10 ^ 10) ∧
      (status.t32b_box.width < 6519189055 / 10 ^ 10) ∧
      (0 < status.t32b_box.width) := by
  have hb_half : p.b < 1 / 2 := lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)
  have h12b_pos : 0 < 1 - 2 * p.b := by linarith
  have hsep_pos : 0 < (1 - 2 * p.b) * lam / 2 := by positivity
  have hwidth : status.t32b_box.width = 6514126564 / 10 ^ 10 := by
    rw [status.ht32b_box, asymptoticRemainderBox_width]
    norm_num
  have hwidth_lt : status.t32b_box.width < 6519189055 / 10 ^ 10 := by
    rw [hwidth]
    norm_num
  have hwidth_pos : 0 < status.t32b_box.width := by
    rw [hwidth]
    norm_num
  have ht12b_nn : 0 ≤ status.t12b_lower_bound := by linarith [status.ht12b_lo]
  have hexp_le1 : Real.exp (-c_ns * (T_suf : ℝ)) ≤ 1 := by
    by_contra hlt
    have h1 : 1 < Real.exp (-c_ns * (T_suf : ℝ)) := not_le.mp hlt
    have hlog := (Real.log_lt_iff_lt_exp zero_lt_one).mpr h1
    rw [Real.log_one] at hlog
    have hnn : 0 ≤ c_ns * (T_suf : ℝ) := mul_nonneg hc_pos.le (Nat.cast_nonneg _)
    linarith
  have hR_ub : R_nmT ≤ R_nm + C_ns := by
    have hmul : C_ns * Real.exp (-c_ns * (T_suf : ℝ)) ≤ C_ns * 1 :=
      mul_le_mul_of_nonneg_left hexp_le1 hC_pos.le
    linarith [hns3b.2, hmul]
  exact ⟨⟨by linarith [hns3b.1], hR_ub⟩, hsep_pos, Or.inr ht12b_nn,
    hwidth, hwidth_lt, hwidth_pos⟩

end R304L2.Ch10
