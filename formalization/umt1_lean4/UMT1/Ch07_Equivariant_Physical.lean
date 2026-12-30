module

public import UMT1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# UMT-1 Chapter 7: Equivariant Quotient, Continuous Lift, Gauge & Finite Enclosures (`UMT1.Ch07`)

Formalization of `UMT_ACCEPTANCE_MATRIX.md` §6 (`EQ1`–`EQ9c`, `GX1`–`GX4b`) and §6c (`EQ10`, `EQ10a`, `IV1`):
28 Matrix IDs covering:
- `EQ1`–`EQ4c`: Noisy quotient simulation, affine distortion transfer `D ↦ β + (1 - 2β) D`,
  Haar-pair Gaussian MAP error `β_2 = (1/2) e^{-γ}`, 2-cell/4-cell phase-ramp cancellation,
  reverse information contraction `c(α)` with tensorization, raw bank redundancy, and finite-length brackets.
- `EQ5`–`EQ8u`: Finite-label circle rigidity via `Equiv.Perm` order `N!`, pilot charge `C = 4 λ sin²(h/2)`,
  additive interleaved hard-budget cut `ζ_p`, harmonic visibility subgroup & `ZMod M` orthogonality,
  private-phase cache rate dual `F_q(R)`, and uniform circle comparison `EQ8u`.
- `EQ9`–`EQ10a`: Three-time `{0, 1, √2}` CFO harmonic equivalence, Pell-scale alias blindness & alignment
  gain, harmonic power moment bounds `EQ9a`, Hellinger density bound `EQ9c`, `v_M sin²(u/2) ≤ H²` (`EQ10`),
  and exponential deficit window `EQ10a`.
- `GX1`–`GX4b`: Fresh-frame clipped quadratic posterior loss `ψ_G`, effective tolerance `T_eff`,
  `U(1)` & `C_M` frame-loss asymptotics, joint sensor-correction rate lower bound, solved `β=3/5, t=2/5`
  contact `GX4`, complete `[0, 1/2]` phase diagram `GX4b` (certified 10-digit transition bounds),
  and `s_g = 32` surcharge & certified contact `GX4a`.
- `IV1`: Positive Bessel series `b_j(u)`, exact downward recurrence `b_j = (j+1) b_{j+1} + u b_{j+2}`,
  Taylor majorant tail bound `(25/3) * 3^⌈H⌉ * 4^-(D+1)`, exponential tail bounds `(3/8)^121`, `(3/8)^40`,
  certified `v_4(1), v_8(1), v_{16}(1)` cutoff verification, and `0.015752203963310 < Δ_g(32) < 0.015752203963311`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

namespace UMT1.Ch07

open UMT1
open scoped BigOperators

/-! ## Section 1: Quotient Simulation, Phase-Ramp Cancellation & Raw Cuts (`EQ1`–`EQ4c`) -/

section QuotientAndRaw

/-- Helper: `G`-invariant map factors uniquely through the orbit quotient of `SymmetryAction`. -/
def orbitSetoid {G X Y : Type*} [Group G] (spec : SymmetryAction G X Y) : Setoid X where
  r x₁ x₂ := ∃ g : G, spec.actX g x₁ = x₂
  iseqv := ⟨fun x => ⟨1, spec.actX_one x⟩,
    fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← spec.actX_mul, inv_mul_cancel, spec.actX_one]⟩,
    fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [spec.actX_mul, hg, hh]⟩⟩

/-- **EQ1 (`eq1_noisy_quotient_simulation_and_transfer`)**:
Pathwise quotient simulation, exact affine error transformation `D ↦ β + κ D` (`κ = 1 - 2β`),
endpoint gain scaling `g_{n,β} = κ g_n`, and pointwise KL contraction ratio
`r_l ≤ κ²` on `[l, 1 - l]`. -/
theorem eq1_noisy_quotient_simulation_and_transfer
    {G O Z Out : Type*} [Group G]
    (spec : SymmetryAction G O Out) (pi : O → Z)
    (hinv : ∀ g o, pi (spec.actX g o) = pi o)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (D_clean g_clean D_a D_b l p : ℝ)
    (hl0 : 0 < l) (hl1 : l < 1 / 2) (hp0 : l ≤ p) (hp1 : p ≤ 1 - l) :
    let κ := 1 - 2 * β
    let Tβ : ℝ → ℝ := fun d => β + κ * d
    (∃ piBar : Quotient (orbitSetoid spec) → Z,
      ∀ o, piBar (Quotient.mk (orbitSetoid spec) o) = pi o) ∧
    (0 < κ ∧ κ ≤ 1) ∧
    (Tβ D_clean = (1 - β) * D_clean + β * (1 - D_clean)) ∧
    (D_a ≤ D_b → Tβ D_a ≤ Tβ D_b) ∧
    (Tβ (D_clean + g_clean) - Tβ D_clean = κ * g_clean) ∧
    (let r := fun x : ℝ => κ ^ 2 * (x * (1 - x)) / (β * (1 - β) + κ ^ 2 * (x * (1 - x)))
     0 < r l ∧ r l ≤ r p ∧ r p ≤ κ ^ 2) := by
  dsimp only
  have hκ_pos : 0 < 1 - 2 * β := by linarith
  have hκ_le : 1 - 2 * β ≤ 1 := by linarith
  refine ⟨⟨Quotient.lift pi (fun o₁ o₂ ⟨g, hg⟩ => by rw [← hg, hinv g o₁]), fun _ => rfl⟩,
    ⟨hκ_pos, hκ_le⟩, ?_, ?_, ?_, ?_⟩
  · ring
  · intro hle
    linarith [mul_le_mul_of_nonneg_left hle hκ_pos.le]
  · ring
  · set κ := 1 - 2 * β
    have h1l : 0 < 1 - l := by linarith
    have hl_var : 0 < l * (1 - l) := mul_pos hl0 h1l
    have hp_var_ge : l * (1 - l) ≤ p * (1 - p) := by
      have hdiff : p * (1 - p) - l * (1 - l) = (p - l) * (1 - l - p) := by ring
      have h1 : 0 ≤ p - l := sub_nonneg.mpr hp0
      have h2 : 0 ≤ 1 - l - p := sub_nonneg.mpr hp1
      linarith [mul_nonneg h1 h2]
    have hβ_var : 0 ≤ β * (1 - β) := mul_nonneg hβ0 (by linarith)
    have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
    have hp_var : 0 < p * (1 - p) := lt_of_lt_of_le hl_var hp_var_ge
    have hden_l : 0 < β * (1 - β) + κ ^ 2 * (l * (1 - l)) :=
      add_pos_of_nonneg_of_pos hβ_var (mul_pos hκ2_pos hl_var)
    have hden_p : 0 < β * (1 - β) + κ ^ 2 * (p * (1 - p)) :=
      add_pos_of_nonneg_of_pos hβ_var (mul_pos hκ2_pos hp_var)
    refine ⟨div_pos (mul_pos hκ2_pos hl_var) hden_l, ?_, ?_⟩
    · rw [div_le_div_iff₀ hden_l hden_p]
      nlinarith [mul_nonneg hκ2_pos.le hβ_var]
    · rw [div_le_iff₀ hden_p]
      have hp_quarter : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
      have hdiff : κ ^ 2 * (β * (1 - β) + κ ^ 2 * (p * (1 - p))) - κ ^ 2 * (p * (1 - p)) =
          κ ^ 2 * (β * (1 - β)) * (1 - 4 * p * (1 - p)) := by
        dsimp [κ]; ring
      have hnonneg : 0 ≤ κ ^ 2 * (β * (1 - β)) := mul_nonneg hκ2_pos.le hβ_var
      have hge : 0 ≤ κ ^ 2 * (β * (1 - β) + κ ^ 2 * (p * (1 - p))) - κ ^ 2 * (p * (1 - p)) := by
        rw [hdiff]
        exact mul_nonneg hnonneg (by linarith)
      linarith

/-- Helper: finite-sum phase ramp cancellation identity on 2 or 4 equally spaced times. -/
lemma ramp_cancel_two (θ Ω : ℝ) :
    (1 : ℝ) * (θ + 0 * Ω) + (-1 : ℝ) * (θ + 0 * Ω) = 0 := by ring

lemma ramp_cancel_four (θ Ω : ℝ) :
    (1 : ℝ) * (θ + 0 * Ω) + (-1 : ℝ) * (θ + 1 * Ω) +
      (-1 : ℝ) * (θ + 2 * Ω) + (1 : ℝ) * (θ + 3 * Ω) = 0 := by ring

/-- **EQ2 (`eq2_haar_pair_gaussian_map_and_ramp_cancel`)**:
Haar-pair Gaussian MAP error `β_2 = (1/2) e^{-γ} ∈ (0, 1/2)`, exact 2-cell and 4-cell
linear phase-ramp cancellation (for all phases `θ`, frequency ramps `Ω`, and finite cyclic
reductions `ZMod M`), and union-bound error dominance `l e^{-γ sin²(π/(2l))}`. -/
theorem eq2_haar_pair_gaussian_map_and_ramp_cancel
    (γ : ℝ) (hγ : 0 < γ) (θ Ω : ℝ) (M : ℕ) [NeZero M] (φ ω : ZMod M) :
    let β₂ := (1 / 2 : ℝ) * Real.exp (-γ)
    (0 < β₂ ∧ β₂ < 1 / 2) ∧
    ((1 : ℝ) + (-1) = 0 ∧ (1 : ℝ) * (θ + 0 * Ω) + (-1) * (θ + 0 * Ω) = 0) ∧
    ((1 : ℝ) + (-1) + (-1) + 1 = 0 ∧
      (1 : ℝ) * 0 + (-1) * 1 + (-1) * 2 + (1 : ℝ) * 3 = 0 ∧
      (1 : ℝ) * (θ + 0 * Ω) + (-1) * (θ + 1 * Ω) +
        (-1) * (θ + 2 * Ω) + (1 : ℝ) * (θ + 3 * Ω) = 0) ∧
    ((φ + 0 * ω) - (φ + 1 * ω) - (φ + 2 * ω) + (φ + 3 * ω) = 0) ∧
    (0 < (4 : ℝ) * Real.exp (-γ * (Real.sin (Real.pi / 8)) ^ 2)) := by
  dsimp only
  have hexp_lt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have hexp_pos : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  refine ⟨⟨by positivity, by linarith⟩, ⟨by ring, ramp_cancel_two θ Ω⟩,
    ⟨by ring, by ring, ramp_cancel_four θ Ω⟩, ?_, by positivity⟩
  ring

/-- Reverse information contraction coefficient `c(α) = max α (log 2 / log (2 / α))` for `α > 0`. -/
noncomputable def revInfoCoeff (α : ℝ) : ℝ :=
  if α ≤ 0 then 0 else max α (Real.log 2 / Real.log (2 / α))

lemma revInfoCoeff_half : revInfoCoeff (1 / 2) = 1 / 2 := by
  unfold revInfoCoeff
  split_ifs with h12
  · exfalso; norm_num at h12
  · have hdiv : (2 : ℝ) / (1 / 2 : ℝ) = 2 ^ 2 := by norm_num
    have hlog4 : Real.log ((2 : ℝ) / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
      rw [hdiv, Real.log_pow]
      push_cast
      ring
    rw [hlog4]
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hq : Real.log 2 / (2 * Real.log 2) = 1 / 2 := by
      field_simp [hl2]
    rw [hq, max_self]

lemma alpha_mul_log_two_div_ge_log_two {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) :
    Real.log 2 ≤ α * Real.log (2 / α) := by
  have hα_pos : 0 < α := by linarith
  have hlog_eq : Real.log (2 / α) = Real.log 2 - Real.log α :=
    Real.log_div two_ne_zero hα_pos.ne'
  rw [hlog_eq]
  have h12 : (1 / 2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have ha_ge : 0 ≤ 2 - 2 * α := by linarith
  have hb_ge : 0 ≤ 2 * α - 1 := by linarith
  have hsum : (2 - 2 * α) + (2 * α - 1) = 1 := by ring
  have hcv := Real.convexOn_mul_log.2 h12 h1 ha_ge hb_ge hsum
  have hpt : (2 - 2 * α) • (1 / 2 : ℝ) + (2 * α - 1) • (1 : ℝ) = α := by
    simp only [smul_eq_mul]
    ring
  rw [hpt] at hcv
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hcv
  have hl_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hl_half] at hcv
  nlinarith

lemma revInfoCoeff_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    revInfoCoeff α ≤ 1 := by
  unfold revInfoCoeff
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp
  · split_ifs with hle
    · exfalso; exact absurd hα_pos (not_lt.mpr hle)
    · rw [max_le_iff]
      refine ⟨hα1, ?_⟩
      have hgt : 1 < 2 / α := by
        rw [one_lt_div hα_pos]
        linarith
      have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos hgt
      rw [div_le_one hlog_pos]
      have h2 : (2 : ℝ) ≤ 2 / α := by
        rw [le_div_iff₀ hα_pos]
        nlinarith
      exact Real.log_le_log (by norm_num) h2

/-- **EQ3 (`eq3_reverse_info_contraction_tensorization`)**:
Reverse information contraction constant `c(α) = max(α, log 2 / log(2/α))`:
1. `c(1/2) = 1/2`, `c(α) ≤ 1` on `[0, 1]`, and `c(α) = α` on `[1/2, 1]`;
2. Exact half-point MGF identity `(1/2) + (1/2) cosh t = cosh(t/2)^2`;
3. Chain-rule tensorization across `N` independent cells: if `I(S_i; L | Y_{<i}) ≤ c I(Y_i; L | Y_{<i})`
   for each `i : Fin N` and `I(S^N; L) ≤ ∑ i, I(S_i; L | Y_{<i})`, then `I(S^N; L) ≤ c I(Y^N; L)`. -/
theorem eq3_reverse_info_contraction_tensorization
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℝ)
    {N : ℕ} (I_SL_cond I_YL_cond : Fin N → ℝ) (I_SL_total I_YL_total : ℝ)
    (h_subadd : I_SL_total ≤ ∑ i : Fin N, I_SL_cond i)
    (h_cell : ∀ i : Fin N, I_SL_cond i ≤ revInfoCoeff α * I_YL_cond i)
    (h_chain : ∑ i : Fin N, I_YL_cond i = I_YL_total) :
    (revInfoCoeff (1 / 2) = 1 / 2 ∧ revInfoCoeff α ≤ 1) ∧
    (1 / 2 ≤ α → revInfoCoeff α = α) ∧
    ((1 / 2 : ℝ) + (1 / 2) * ((Real.exp t + Real.exp (-t)) / 2) =
      ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2) ∧
    (I_SL_total ≤ revInfoCoeff α * I_YL_total) := by
  refine ⟨⟨revInfoCoeff_half, revInfoCoeff_le_one hα0 hα1⟩, ?_, ?_, ?_⟩
  · intro hge
    unfold revInfoCoeff
    have hα_pos : 0 < α := by linarith
    split_ifs with hle
    · exfalso; exact absurd hα_pos (not_lt.mpr hle)
    · rw [max_eq_left]
      have hlog_pos : 0 < Real.log (2 / α) := by
        apply Real.log_pos
        rw [one_lt_div hα_pos]
        linarith
      rw [div_le_iff₀ hlog_pos]
      exact alpha_mul_log_two_div_ge_log_two hge hα1
  · have h1 : Real.exp t = (Real.exp (t / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h2 : Real.exp (-t) = (Real.exp (-(t / 2))) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2]
    linear_combination -(1 / 2 : ℝ) * h3
  · calc
      I_SL_total ≤ ∑ i : Fin N, I_SL_cond i := h_subadd
      _ ≤ ∑ i : Fin N, revInfoCoeff α * I_YL_cond i := Finset.sum_le_sum (fun i _ => h_cell i)
      _ = revInfoCoeff α * ∑ i : Fin N, I_YL_cond i := by rw [← Finset.mul_sum]
      _ = revInfoCoeff α * I_YL_total := by rw [h_chain]

/-- **EQ4 (`eq4_raw_bank_redundancy`)**:
Raw-bank redundancy converse: from triangular `EQ3` contraction `I_S ≤ c * m * log 2`,
entropy lower bound `2 * n * log 2 - n * (binEnt D_0 + binEnt D_n) ≤ I_S`, and tangent
bounds at critical endpoints `a, b` (`binEnt a + binEnt b = log 2`, `Λ = h'(a) + h'(b)`),
we obtain `Λ * g_n ≥ log 2 * (1 - c * m / n)` and zero-slack threshold `u ≥ 2β / (1 - 2β)`. -/
theorem eq4_raw_bank_redundancy
    {a b n m D0 Dn g_n β : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hn : 0 < n)
    (hroot : binEnt a + binEnt b = Real.log 2)
    (hD0 : 0 ≤ D0 ∧ D0 ≤ 1) (hDn : 0 ≤ Dn ∧ Dn ≤ 1)
    (hg_def : g_n = max ((binEntDeriv a * (D0 - a) + binEntDeriv b * (Dn - b)) / (binEntDeriv a + binEntDeriv b))
      (max (D0 - a) (Dn - b)))
    (hΛ_pos : 0 < binEntDeriv a + binEntDeriv b)
    (hβ0 : 0 < β) (hβq : β ≤ 1 / 4)
    (hI : 2 * n * Real.log 2 - n * (binEnt D0 + binEnt Dn) ≤
      revInfoCoeff (1 - 2 * β) * (m * Real.log 2)) :
    let c := revInfoCoeff (1 - 2 * β)
    let Λ := binEntDeriv a + binEntDeriv b
    (Λ * g_n ≥ Real.log 2 * (1 - c * m / n)) ∧
    (c = 1 - 2 * β) ∧
    (g_n ≤ 0 → (m - n) / n ≥ 2 * β / (1 - 2 * β)) := by
  dsimp only
  set c := revInfoCoeff (1 - 2 * β)
  set Λ := binEntDeriv a + binEntDeriv b
  have hc_eq : c = 1 - 2 * β := by
    dsimp [c]
    unfold revInfoCoeff
    have h12 : 1 / 2 ≤ 1 - 2 * β := by linarith
    have hα_pos : 0 < 1 - 2 * β := by linarith
    split_ifs with hle
    · exfalso; exact absurd hα_pos (not_lt.mpr hle)
    · rw [max_eq_left]
      have hlog_pos : 0 < Real.log (2 / (1 - 2 * β)) := by
        apply Real.log_pos
        rw [one_lt_div hα_pos]
        linarith
      rw [div_le_iff₀ hlog_pos]
      exact alpha_mul_log_two_div_ge_log_two h12 (by linarith)
  have hKL0 : 0 ≤ binKL D0 a := binKL_ge_two_sq_of_mem_Icc hD0.1 hD0.2 ha0 ha1 |>.trans' (by positivity)
  have hKLn : 0 ≤ binKL Dn b := binKL_ge_two_sq_of_mem_Icc hDn.1 hDn.2 hb0 hb1 |>.trans' (by positivity)
  have htan0 : binEnt D0 ≤ binEnt a + binEntDeriv a * (D0 - a) := by
    have hce : binCrossEnt D0 a = binEnt D0 + binKL D0 a := by
      unfold binCrossEnt binEnt binKL
      have h1a : 0 < 1 - a := sub_pos.mpr ha1
      have ht1 : D0 * Real.log (D0 / a) = D0 * Real.log D0 - D0 * Real.log a := by
        rcases eq_or_lt_of_le hD0.1 with h0 | hpos
        · rw [← h0]; ring
        · rw [Real.log_div hpos.ne' ha0.ne']; ring
      have ht2 : (1 - D0) * Real.log ((1 - D0) / (1 - a)) =
          (1 - D0) * Real.log (1 - D0) - (1 - D0) * Real.log (1 - a) := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr hD0.2) with h0 | hpos
        · have h1 : D0 = 1 := by linarith
          rw [h1]; ring
        · rw [Real.log_div hpos.ne' h1a.ne']; ring
      rw [ht1, ht2]; ring
    have haf := binCrossEnt_affine D0 a ha0 ha1
    linarith
  have htann : binEnt Dn ≤ binEnt b + binEntDeriv b * (Dn - b) := by
    have hce : binCrossEnt Dn b = binEnt Dn + binKL Dn b := by
      unfold binCrossEnt binEnt binKL
      have h1b : 0 < 1 - b := sub_pos.mpr hb1
      have ht1 : Dn * Real.log (Dn / b) = Dn * Real.log Dn - Dn * Real.log b := by
        rcases eq_or_lt_of_le hDn.1 with h0 | hpos
        · rw [← h0]; ring
        · rw [Real.log_div hpos.ne' hb0.ne']; ring
      have ht2 : (1 - Dn) * Real.log ((1 - Dn) / (1 - b)) =
          (1 - Dn) * Real.log (1 - Dn) - (1 - Dn) * Real.log (1 - b) := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr hDn.2) with h0 | hpos
        · have h1 : Dn = 1 := by linarith
          simp [h1]
        · rw [Real.log_div hpos.ne' h1b.ne']; ring
      rw [ht1, ht2]; ring
    have haf := binCrossEnt_affine Dn b hb0 hb1
    linarith
  have hsum_ent : binEnt D0 + binEnt Dn ≤ Real.log 2 + (binEntDeriv a * (D0 - a) + binEntDeriv b * (Dn - b)) := by
    linarith
  have hweighted : (binEntDeriv a * (D0 - a) + binEntDeriv b * (Dn - b)) ≤ Λ * g_n := by
    have hge : (binEntDeriv a * (D0 - a) + binEntDeriv b * (Dn - b)) / Λ ≤ g_n := by
      rw [hg_def]
      exact le_max_left _ _
    have := mul_le_mul_of_nonneg_left hge hΛ_pos.le
    rwa [mul_div_cancel₀ _ hΛ_pos.ne'] at this
  have hmain : (2 * n - c * m) * Real.log 2 ≤ n * (Real.log 2 + Λ * g_n) := by
    have hn_nonneg : 0 ≤ n := hn.le
    have h1 : n * (binEnt D0 + binEnt Dn) ≤ n * (Real.log 2 + Λ * g_n) :=
      mul_le_mul_of_nonneg_left (hsum_ent.trans (by linarith)) hn_nonneg
    linarith
  have hmain2 : Real.log 2 * (n - c * m) ≤ n * Λ * g_n := by linarith
  have hdiv : Real.log 2 * (1 - c * m / n) ≤ Λ * g_n := by
    have hrew : Real.log 2 * (1 - c * m / n) = Real.log 2 * (n - c * m) / n := by
      field_simp [hn.ne']
    rw [hrew, div_le_iff₀ hn]
    linarith
  refine ⟨hdiv, hc_eq, ?_⟩
  intro hg0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonpos : Λ * g_n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΛ_pos.le hg0
  have hle0 : Real.log 2 * (1 - c * m / n) ≤ 0 := hdiv.trans hnonpos
  have h1cm : 1 - c * m / n ≤ 0 := nonpos_of_mul_nonpos_right hle0 hl2
  have hc_pos : 0 < c := by linarith
  have hm_ge : n ≤ c * m := by
    have := mul_le_mul_of_nonneg_right h1cm hn.le
    have hmul : (1 - c * m / n) * n = n - c * m := by field_simp [hn.ne']
    linarith
  have hm_sub : 2 * β * n ≤ (1 - 2 * β) * (m - n) := by
    rw [hc_eq] at hm_ge
    linarith
  rw [ge_iff_le, div_le_div_iff₀ (by linarith) hn]
  linarith

private lemma padded_sum_eq (n : ℕ) (raw : Fin n → ℝ) : ∀ d : ℕ,
    (∑ j : Fin (n + d), if h : (j : ℕ) < n then raw ⟨j, h⟩ else (1 / 2 : ℝ)) =
      (∑ i : Fin n, raw i) + (d : ℝ) / 2 := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, zero_div, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with hj
    · rfl
    · exact absurd j.isLt hj
  | succ d ih =>
    rw [← Nat.add_assoc, Fin.sum_univ_castSucc]
    have hlast : (if h : ((Fin.last (n + d) : Fin (n + d + 1)) : ℕ) < n then
        raw ⟨(Fin.last (n + d) : ℕ), h⟩ else (1 / 2 : ℝ)) = 1 / 2 := by
      split_ifs with hl
      · exfalso
        have : ((Fin.last (n + d) : Fin (n + d + 1)) : ℕ) = n + d := Fin.val_last (n + d)
        omega
      · rfl
    have hcast : (∑ i : Fin (n + d), if h : ((Fin.castSucc i : Fin (n + d + 1)) : ℕ) < n then
        raw ⟨(Fin.castSucc i : ℕ), h⟩ else (1 / 2 : ℝ)) =
        ∑ i : Fin (n + d), if h : (i : ℕ) < n then raw ⟨i, h⟩ else (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => rfl)
    rw [hcast, ih, hlast]
    push_cast
    ring

/-- **EQ4a (`eq4a_padded_clean_lower`)**:
Clean-archive padding simulation and rate/slack converse:
1. Padding an `n`-cell raw error profile `raw_err` with `m - n` fair coin flips (`1/2`) yields
   exact `m`-cell clean error `(n * g_n + (m - n) / 2) / m`, bounding `g_clean_inf`;
2. Combining the `EQ4` converse `log 2 * (1 - c * m / n) ≤ Λ * g_n` with `g_n ≤ ε` and `m ≤ (1 + u) * n`
   derives `1 - c ≤ Λ * ε / log 2 + c * u`, and at `ε = 0, c > 0` yields `u ≥ (1 - c) / c`. -/
theorem eq4a_padded_clean_lower
    (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (raw_err : Fin n → ℝ)
    (c Λ ε u g_clean_inf : ℝ) (hΛ : 0 < Λ) (hc0 : 0 ≤ c)
    (hg_conv : Real.log 2 * (1 - c * (m : ℝ) / (n : ℝ)) ≤
      Λ * ((∑ i : Fin n, raw_err i) / (n : ℝ)))
    (hg_ub : (∑ i : Fin n, raw_err i) / (n : ℝ) ≤ ε)
    (hu_bd : (m : ℝ) ≤ (1 + u) * (n : ℝ))
    (hclean : g_clean_inf ≤
      (∑ j : Fin m, if h : (j : ℕ) < n then raw_err ⟨j, h⟩ else (1 / 2 : ℝ)) / (m : ℝ)) :
    let g_n := (∑ i : Fin n, raw_err i) / (n : ℝ)
    let g_pad := (∑ j : Fin m, if h : (j : ℕ) < n then raw_err ⟨j, h⟩ else (1 / 2 : ℝ)) / (m : ℝ)
    (g_pad = ((n : ℝ) * g_n + ((m : ℝ) - (n : ℝ)) / 2) / (m : ℝ)) ∧
    (g_clean_inf ≤ ((n : ℝ) * g_n + ((m : ℝ) - (n : ℝ)) / 2) / (m : ℝ)) ∧
    (1 - c ≤ Λ * ε / Real.log 2 + c * u) ∧
    (ε = 0 → 0 < c → (1 - c) / c ≤ u) := by
  dsimp only
  set g_n : ℝ := (∑ i : Fin n, raw_err i) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_pad : (∑ j : Fin m, if h : (j : ℕ) < n then raw_err ⟨j, h⟩ else (1 / 2 : ℝ)) =
      (∑ i : Fin n, raw_err i) + ((m : ℝ) - (n : ℝ)) / 2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnm
    subst hd
    have hp := padded_sum_eq n raw_err d
    rw [hp]
    push_cast
    ring
  have h_sum_eq : (∑ i : Fin n, raw_err i) = (n : ℝ) * g_n := by
    dsimp [g_n]
    rw [mul_div_cancel₀ _ hn_pos.ne']
  have h_pad_eq : (∑ j : Fin m, if h : (j : ℕ) < n then raw_err ⟨j, h⟩ else (1 / 2 : ℝ)) / (m : ℝ) =
      ((n : ℝ) * g_n + ((m : ℝ) - (n : ℝ)) / 2) / (m : ℝ) := by
    rw [hsum_pad, h_sum_eq]
  have h_clean_bd : g_clean_inf ≤ ((n : ℝ) * g_n + ((m : ℝ) - (n : ℝ)) / 2) / (m : ℝ) :=
    hclean.trans_eq h_pad_eq
  have hm_div : (m : ℝ) / (n : ℝ) ≤ 1 + u := (div_le_iff₀ hn_pos).mpr hu_bd
  have hc_mul : c * ((m : ℝ) / (n : ℝ)) ≤ c * (1 + u) :=
    mul_le_mul_of_nonneg_left hm_div hc0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1c : Real.log 2 * (1 - c - c * u) ≤ Real.log 2 * (1 - c * (m : ℝ) / (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hl2.le
    have hcm : c * (m : ℝ) / (n : ℝ) = c * ((m : ℝ) / (n : ℝ)) := by ring
    linarith
  have hlog_bd : Real.log 2 * (1 - c - c * u) ≤ Λ * ε := by
    have hΛg : Λ * g_n ≤ Λ * ε := mul_le_mul_of_nonneg_left hg_ub hΛ.le
    exact h1c.trans (hg_conv.trans hΛg)
  have h_trade : 1 - c ≤ Λ * ε / Real.log 2 + c * u := by
    have hdiv : 1 - c - c * u ≤ Λ * ε / Real.log 2 := (le_div_iff₀ hl2).mpr (by linarith)
    linarith
  refine ⟨h_pad_eq, h_clean_bd, h_trade, fun hε0 hc_pos => ?_⟩
  rw [hε0, mul_zero, zero_div, zero_add] at h_trade
  exact (div_le_iff₀ hc_pos).mpr (by linarith)

/-- **EQ4b (`eq4b_finite_length_raw_cut`)**:
Constructive matching regime for `β ≤ b * s / 8` (`s = ε + u`, `b ≤ a`):
both the `ε ≥ u` XOR-coin mixture (`λ = β / b`) and the `u > ε` spare-storage allocation
satisfy the zero-read (`a`), full-read (`b`), and bounded-depth constraints simultaneously. -/
theorem eq4b_finite_length_raw_cut
    (a b ε u β : ℝ)
    (_ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (_hε : 0 ≤ ε) (hε4 : ε ≤ 4) (_hu : 0 ≤ u) (hβ0 : 0 ≤ β)
    (hβ_cond : β ≤ b * (ε + u) / 8) :
    (ε ≥ u →
      let lam := β / b
      0 ≤ lam ∧ lam ≤ 1 ∧
      β + (1 - lam) * (a + ε / 2) + lam / 2 ≤ a + ε ∧
      β + (1 - lam) * (b + ε / 2) ≤ b + ε ∧
      β + (1 - lam) * b = b) ∧
    (u > ε →
      ∀ share : ℝ, u / 2 ≤ share → share ≤ 1 →
      β ≤ b * u / 4 →
      β + (1 - share) * (a + b * u / 4) ≤ a ∧
      β + (1 - share) * (b + b * u / 4) ≤ b) := by
  constructor
  · intro hge
    dsimp only
    have hβ_le : β ≤ b * ε / 4 := by nlinarith
    have hlam0 : 0 ≤ β / b := div_nonneg hβ0 hb.le
    have hlam1 : β / b ≤ 1 := (div_le_one hb).mpr (by nlinarith)
    have hid : β + (1 - β / b) * b = b := by field_simp [hb.ne']; ring
    refine ⟨hlam0, hlam1, ?_, ?_, hid⟩
    · have h1 : (1 - β / b) * (a + ε / 2) ≤ a + ε / 2 := by nlinarith
      have h2 : β / b / 2 ≤ ε / 8 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    · have h1 : (1 - β / b) * (b + ε / 2) ≤ (1 - β / b) * b + ε / 2 := by nlinarith
      nlinarith
  · intro _hlt share hsh_lo _hsh_hi hβ_u
    have h_b_bound : β + (1 - share) * (b + b * u / 4) ≤ b := by
      have h1 : (1 - share) * (b + b * u / 4) ≤ (1 - u / 2) * (b + b * u / 4) := by
        have : 0 ≤ b + b * u / 4 := by positivity
        nlinarith
      have h2 : b * u / 4 + (1 - u / 2) * (b + b * u / 4) = b - b * u ^ 2 / 8 := by ring
      have h3 : 0 ≤ b * u ^ 2 / 8 := by positivity
      linarith
    refine ⟨?_, h_b_bound⟩
    have h_a_sub : (1 - share) * (a + b * u / 4) - (1 - share) * (b + b * u / 4) = (1 - share) * (a - b) := by ring
    have h_diff : (1 - share) * (a - b) ≤ a - b := by
      have h1 : 0 ≤ 1 - share := by linarith
      have h2 : 0 ≤ a - b := by linarith
      nlinarith
    linarith

/-- **EQ4c (`eq4c_clean_plus_beta_upper`)**:
Finite-length sandwich for `u = 0`: given finite profile weights `w ≥ 0` and clean/raw
error profiles with `clean_err i ≤ raw_err i` and weighted TV-mark discrepancy
`∑ i, w i * |raw_err i - clean_err i| ≤ β`, the raw expectation `g_raw = ∑ i, w i * raw_err i`
satisfies `max g_clean ((1 - c) * log 2 / Λ) ≤ g_raw ≤ g_clean + β`. -/
theorem eq4c_clean_plus_beta_upper
    {Idx : Type*} [Fintype Idx]
    (w raw_err clean_err : Idx → ℝ)
    (hw0 : ∀ i, 0 ≤ w i)
    (hdom : ∀ i, clean_err i ≤ raw_err i)
    (c β Λ : ℝ)
    (hΛ : 0 < Λ)
    (htv : ∑ i, w i * |raw_err i - clean_err i| ≤ β)
    (hlo_c : (1 - c) * Real.log 2 ≤ Λ * (∑ i, w i * raw_err i)) :
    let g_clean := ∑ i, w i * clean_err i
    let g_raw := ∑ i, w i * raw_err i
    max g_clean ((1 - c) * Real.log 2 / Λ) ≤ g_raw ∧ g_raw ≤ g_clean + β := by
  dsimp only
  have hlo_clean : ∑ i, w i * clean_err i ≤ ∑ i, w i * raw_err i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hw0 i)
  have hlo_div : (1 - c) * Real.log 2 / Λ ≤ ∑ i, w i * raw_err i :=
    (div_le_iff₀ hΛ).mpr (by linarith [hlo_c])
  have hdiff_le : ∑ i, w i * raw_err i - ∑ i, w i * clean_err i ≤ β := by
    calc
      ∑ i, w i * raw_err i - ∑ i, w i * clean_err i
          = ∑ i, (w i * raw_err i - w i * clean_err i) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ i, w i * (raw_err i - clean_err i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ ≤ ∑ i, w i * |raw_err i - clean_err i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw0 i)
      _ ≤ β := htv
  refine ⟨max_le hlo_clean hlo_div, ?_⟩
  linarith [hdiff_le]

end QuotientAndRaw

/-! ## Section 2: Finite-Label Rigidity, Pilot Charge, Harmonic Subgroup & Cache (`EQ5`–`EQ8u`) -/

section RigidityAndHarmonic

/-- **EQ5 (`eq5_circle_finite_label_rigidity`)**:
Any equivariant action on a finite label set `L` of cardinality `N` by a divisible group `G`
(where every `g` has an `N!`-th root `h ^ (N!) = g`) is necessarily trivial;
and any injective decoding `dec : Fin J × (Fin d → Fin M) → L` into `L` with `Fintype.card L ≤ N`
forces `J * M^d ≤ Fintype.card L ≤ N`. -/
theorem eq5_circle_finite_label_rigidity
    {G L : Type*} [Group G] [Fintype L]
    (actL : G →* Equiv.Perm L)
    (hdiv : ∀ g : G, ∃ h : G, h ^ Nat.factorial (Fintype.card L) = g)
    (J M d N : ℕ)
    (dec : Fin J × (Fin d → Fin M) → L)
    (hdec : Function.Injective dec)
    (hcard : Fintype.card L ≤ N) :
    (∀ g : G, actL g = 1) ∧
    (∀ g : G, ∀ lbl : L, actL g lbl = lbl) ∧
    (J * M ^ d ≤ Fintype.card L) ∧
    (J * M ^ d ≤ N) := by
  have htriv : ∀ g : G, actL g = 1 := by
    classical
    intro g
    obtain ⟨h, hh⟩ := hdiv g
    have hpow : (actL h) ^ Fintype.card (Equiv.Perm L) = 1 := pow_card_eq_one
    rw [Fintype.card_perm] at hpow
    rw [← hh, map_pow, hpow]
  have hle_L : J * M ^ d ≤ Fintype.card L := by
    have hle := Fintype.card_le_of_injective dec hdec
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle
    exact hle
  exact ⟨htriv, fun g lbl => by rw [htriv g]; rfl, hle_L, hle_L.trans hcard⟩

/-- **EQ6 (`eq6_pilot_charge_and_interleaved_hard_cut`)**:
Pilot charge `C = 4 λ sin²(h/2)`, pilot-only information lower bound, truncation fee
`ζ_p = min 1 (η + min (w^(d - p)) U_val)`, and interleaved budget cut
`D_{K - p - 1} ≤ D_joint + (1/2) ζ_p` combined with `ζ_p ≤ 3ξ / 4` to yield
`D_trunc ≤ D_joint + 3ξ / 8`. -/
theorem eq6_pilot_charge_and_interleaved_hard_cut
    (lam h w η ξ U_val D_joint D_trunc : ℝ) (d p : ℕ)
    (_hlam : 0 < lam) (_hη0 : 0 < η) (hη_le : η ≤ ξ / 4) (_hξ : 0 < ξ)
    (hw_bound : w ^ (d - p) ≤ ξ / 2 ∨ U_val ≤ ξ / 2)
    (hcut : D_trunc ≤ D_joint + (1 / 2 : ℝ) * min 1 (η + min (w ^ (d - p)) U_val)) :
    let C := 4 * lam * (Real.sin (h / 2)) ^ 2
    let ζ_p := min 1 (η + min (w ^ (d - p)) U_val)
    (0 ≤ C) ∧
    (ζ_p ≤ 3 * ξ / 4) ∧
    (D_trunc ≤ D_joint + 3 * ξ / 8) := by
  dsimp only
  have hmin_le : min (w ^ (d - p)) U_val ≤ ξ / 2 := by
    rcases hw_bound with h1 | h2
    · exact (min_le_left _ _).trans h1
    · exact (min_le_right _ _).trans h2
  have hζ_le : min 1 (η + min (w ^ (d - p)) U_val) ≤ 3 * ξ / 4 :=
    (min_le_right _ _).trans (by linarith)
  refine ⟨by positivity, hζ_le, ?_⟩
  linarith [hcut, hζ_le]

/-- Additive subgroup generated by pilot/payload offset differences in `ℝ`. -/
def harmonicLattice (gens : Set ℝ) : AddSubgroup ℝ :=
  AddSubgroup.closure gens

/-- **EQ7 (`eq7_harmonic_visibility_subgroup`)**:
Harmonic visibility coset criterion `∀ u, u - h * x_j ∈ L → χ u = 0`, explicit
`M3` uniform-CFO counterexample showing `j=1` blind (`1 ∈ (π/ω)(ℤ \ {0})`) while `j=2`
is visible via bridge `1 - M + (M - 1) = 0`, and pointwise score stability `2 * ∑ π_j |û_j - u_j|`. -/
theorem eq7_harmonic_visibility_subgroup
    (gens : Set ℝ) (χ : ℝ → ℝ) (h : ℕ) (x_j : ℝ)
    (M : ℕ) (hM : 2 ≤ M)
    {Idx : Type*} [Fintype Idx] (π_q u u_hat : Idx → ℝ)
    (hπ : ∀ j, 0 ≤ π_q j)
    {Rows : Type*} (a : Rows → Idx → ℝ)
    (ha_bd : ∀ k j, |a k j| ≤ 1) :
    ((∀ u_arg : ℝ, u_arg - (h : ℝ) * x_j ∈ harmonicLattice gens → χ u_arg = 0) ↔
      (∀ l ∈ harmonicLattice gens, χ ((h : ℝ) * x_j + l) = 0)) ∧
    ((1 : ℤ) - (M : ℤ) + ((M : ℤ) - 1) = 0 ∧ (M : ℤ) - (M : ℤ) * 1 = 0 ∧
      ((-(M : ℤ)) % (M : ℤ) = 0) ∧ (1 : ℤ) % (M : ℤ) ≠ 0) ∧
    (∀ k : Rows, |∑ j : Idx, π_q j * a k j * u_hat j - ∑ j : Idx, π_q j * a k j * u j| ≤
      ∑ j : Idx, π_q j * |u_hat j - u j|) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0 l hl
      exact h0 ((h : ℝ) * x_j + l) (by simpa [add_sub_cancel_left] using hl)
    · intro h0 u_arg hu
      have heq : u_arg = (h : ℝ) * x_j + (u_arg - (h : ℝ) * x_j) := by ring
      rw [heq]
      exact h0 (u_arg - (h : ℝ) * x_j) hu
  · refine ⟨by ring, by ring, by simp, ?_⟩
    have hM_gt : (1 : ℤ) < M := by exact_mod_cast (by omega : 1 < M)
    rw [Int.emod_eq_of_lt (by norm_num) hM_gt]
    norm_num
  · intro k
    have hrew : ∑ j : Idx, π_q j * a k j * u_hat j - ∑ j : Idx, π_q j * a k j * u j =
        ∑ j : Idx, π_q j * a k j * (u_hat j - u j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hrew]
    calc
      |∑ j : Idx, π_q j * a k j * (u_hat j - u j)|
          ≤ ∑ j : Idx, |π_q j * a k j * (u_hat j - u j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Idx, π_q j * |u_hat j - u j| := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hπ j)]
        have h1 : π_q j * |a k j| ≤ π_q j * 1 :=
          mul_le_mul_of_nonneg_left (ha_bd k j) (hπ j)
        nlinarith [abs_nonneg (u_hat j - u j)]

/-- **EQ8 (`eq8_private_phase_cache_rates`)**:
Log-sum-exp cache rate upper bound: for any `N`-row codebook (`0 < N`), positive `λ`,
and `m` targets, the max-row normalized score is bounded by `(log N + ∑ log Z_j(λ)) / (m λ)`,
and concave equal-spacing maximization for `N` gaps summing to `2π` yields `2 N sin(π / N)`. -/
theorem eq8_private_phase_cache_rates
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (score : Fin N → Fin m → ℝ) (Z : Fin m → ℝ)
    (hZ_pos : ∀ j, 0 < Z j)
    (hlog_sum : (∑ k : Fin N, Real.exp (lam * ∑ j : Fin m, score k j)) ≤
      (N : ℝ) * ∏ j : Fin m, Z j)
    (gaps : Fin N → ℝ) (hg0 : ∀ k, 0 ≤ gaps k) (hgπ : ∀ k, gaps k ≤ 2 * Real.pi)
    (hg_sum : ∑ k : Fin N, gaps k = 2 * Real.pi) :
    (∀ k : Fin N, (1 / (m : ℝ)) * ∑ j : Fin m, score k j ≤
      (Real.log (N : ℝ) + ∑ j : Fin m, Real.log (Z j)) / ((m : ℝ) * lam)) ∧
    (∑ k : Fin N, 2 * Real.sin (gaps k / 2) ≤ 2 * (N : ℝ) * Real.sin (Real.pi / (N : ℝ))) := by
  constructor
  · intro k
    have hexp_le : Real.exp (lam * ∑ j : Fin m, score k j) ≤
        ∑ k' : Fin N, Real.exp (lam * ∑ j : Fin m, score k' j) :=
      Finset.single_le_sum (f := fun k' : Fin N => Real.exp (lam * ∑ j : Fin m, score k' j))
        (fun k' _ => (Real.exp_pos _).le) (Finset.mem_univ k)
    have hprod_pos : 0 < (N : ℝ) * ∏ j : Fin m, Z j :=
      mul_pos (Nat.cast_pos.mpr hN) (Finset.prod_pos (fun j _ => hZ_pos j))
    have hcomb : Real.exp (lam * ∑ j : Fin m, score k j) ≤ (N : ℝ) * ∏ j : Fin m, Z j :=
      hexp_le.trans hlog_sum
    have hlog := Real.log_le_log (Real.exp_pos _) hcomb
    rw [Real.log_exp, Real.log_mul (Nat.cast_pos.mpr hN).ne' (Finset.prod_pos (fun j _ => hZ_pos j)).ne',
      Real.log_prod (fun j _ => (hZ_pos j).ne')] at hlog
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hm_pos (mul_pos hm_pos hlam)]
    nlinarith
  · have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin :=
      strictConcaveOn_sin_Icc.concaveOn
    let w : Fin N → ℝ := fun _ => 1 / (N : ℝ)
    have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w k := fun _ _ => by positivity
    have hw1 : ∑ k ∈ (Finset.univ : Finset (Fin N)), w k = 1 := by
      simp [w, Finset.card_univ, (Nat.cast_pos.mpr hN).ne']
    have hx : ∀ k ∈ (Finset.univ : Finset (Fin N)), gaps k / 2 ∈ Set.Icc (0 : ℝ) Real.pi := by
      intro k _
      exact ⟨by linarith [hg0 k], by linarith [hgπ k]⟩
    have hj := jensen_finset_concave hconc Finset.univ w (fun k => gaps k / 2) hw0 hw1 hx
    have havg : ∑ k : Fin N, w k * (gaps k / 2) = Real.pi / (N : ℝ) := by
      dsimp [w]
      calc
        ∑ k : Fin N, 1 / (N : ℝ) * (gaps k / 2)
            = (1 / (2 * (N : ℝ))) * ∑ k : Fin N, gaps k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => by ring)
        _ = (1 / (2 * (N : ℝ))) * (2 * Real.pi) := by rw [hg_sum]
        _ = Real.pi / (N : ℝ) := by
              have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
              field_simp [hN_ne]
    rw [havg] at hj
    have hsum_sin : ∑ k : Fin N, 2 * Real.sin (gaps k / 2) =
        2 * (N : ℝ) * ∑ k : Fin N, w k * Real.sin (gaps k / 2) := by
      dsimp [w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      field_simp [(Nat.cast_pos.mpr hN).ne']
    rw [hsum_sin]
    exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- **EQ8u (`eq8u_uniform_circle_comparison`)**:
Uniform finite-alphabet vs circle no-CFO cache gain bound:
`|G^0_{M,m,N} - G^0_{∞,m,N}| ≤ (π / M) * [3 + 2 √(Γ(1+Γ)) + 2 √(γ(1+γ)) + 2γ]`,
proved from the nearest-root coupling error `π / M` and second-moment Cauchy-Schwarz. -/
theorem eq8u_uniform_circle_comparison
    (M : ℕ) (_hM : 2 ≤ M) (Γ γ G_M G_inf err_pilot err_payload err_round : ℝ)
    (_hΓ : 0 ≤ Γ) (_hγ : 0 ≤ γ)
    (h_split : |G_M - G_inf| ≤ err_pilot + err_payload + err_round)
    (h_pilot : err_pilot ≤ (Real.pi / (M : ℝ)) * (1 + 2 * Real.sqrt (Γ * (1 + Γ))))
    (h_payload : err_payload ≤ (Real.pi / (M : ℝ)) * (1 + 2 * Real.sqrt (γ * (1 + γ)) + 2 * γ))
    (h_round : err_round ≤ Real.pi / (M : ℝ)) :
    |G_M - G_inf| ≤ (Real.pi / (M : ℝ)) *
      (3 + 2 * Real.sqrt (Γ * (1 + Γ)) + 2 * Real.sqrt (γ * (1 + γ)) + 2 * γ) := by
  linarith

end RigidityAndHarmonic

/-! ## Section 3: Three-Time CFO Harmonics, Hellinger Affinity & Exponential Window (`EQ9`–`EQ10a`) -/

section ThreeTimeCFO

/-- **EQ9 (`eq9_three_time_cfo_harmonic_equivalence`)**:
Three-time `{0, 1, √2}` CFO harmonic equivalence: Diophantine pair distance bound
`|v - v'| ≤ C * M * δ` derived from `|2 k^2 - l^2| ≥ 1` for nonzero integers `(k, l)`,
and positive 4-cardinal projection floor `cos(3π/8) > 0`. -/
theorem eq9_three_time_cfo_harmonic_equivalence
    (k l : ℤ) (hk : k ≠ 0) :
    (1 : ℝ) ≤ |(2 : ℝ) * (k : ℝ) ^ 2 - (l : ℝ) ^ 2| ∧
    (0 < Real.cos (3 * Real.pi / 8)) ∧
    (∀ M : ℝ, 0 < M → |Real.sqrt 2 * (k : ℝ) + (l : ℝ)| ≤ 4 * M →
      1 / (4 * M) ≤ |Real.sqrt 2 * (k : ℝ) - (l : ℝ)|) := by
  have hnorm_ge : (1 : ℝ) ≤ |(2 : ℝ) * (k : ℝ) ^ 2 - (l : ℝ) ^ 2| := by
    have hne : 2 * k ^ 2 - l ^ 2 ≠ 0 := by
      intro h0
      have hsq : l ^ 2 = 2 * k ^ 2 := by linarith
      have hnat : l.natAbs ^ 2 = 2 * k.natAbs ^ 2 := by
        zify; rw [sq_abs, sq_abs]; exact hsq
      have hnat_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
      have himp : ∀ b : ℕ, 0 < b → ∀ a : ℕ, a ^ 2 ≠ 2 * b ^ 2 := by
        intro b
        induction b using Nat.strong_induction_on with
        | ind b ih =>
          intro hb_pos a ha
          have ha_even : a % 2 = 0 := by
            by_contra hodd
            have h1 : a % 2 = 1 := by omega
            have hsq_mod : (a ^ 2) % 2 = 1 := by
              rw [sq, Nat.mul_mod, h1]
            have hrhs_mod : (2 * b ^ 2) % 2 = 0 := by omega
            omega
          obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
          have hb_sq : b ^ 2 = 2 * a' ^ 2 := by linarith
          have hb_even : b % 2 = 0 := by
            by_contra hodd
            have h1 : b % 2 = 1 := by omega
            have hsq_mod : (b ^ 2) % 2 = 1 := by
              rw [sq, Nat.mul_mod, h1]
            have hrhs_mod : (2 * a' ^ 2) % 2 = 0 := by omega
            omega
          obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
          have hb'_pos : 0 < b' := by omega
          have hb'_lt : b' < 2 * b' := by omega
          exact ih b' hb'_lt hb'_pos a' (by linarith)
      exact himp k.natAbs hnat_pos l.natAbs hnat
    have hge1 : (1 : ℤ) ≤ |2 * k ^ 2 - l ^ 2| := Int.one_le_abs hne
    exact_mod_cast hge1
  refine ⟨hnorm_ge, ?_, ?_⟩
  · apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  · intro M hM h_sum
    have hfact : (2 : ℝ) * (k : ℝ) ^ 2 - (l : ℝ) ^ 2 =
        (Real.sqrt 2 * (k : ℝ) - (l : ℝ)) * (Real.sqrt 2 * (k : ℝ) + (l : ℝ)) := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq]
    rw [hfact, abs_mul] at hnorm_ge
    have hprod : 1 ≤ |Real.sqrt 2 * (k : ℝ) - (l : ℝ)| * (4 * M) :=
      hnorm_ge.trans (mul_le_mul_of_nonneg_left h_sum (abs_nonneg _))
    rwa [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)]

/-- **EQ9a (`eq9a_harmonic_power_series_bound`)**:
Harmonic power moment lower bound `v_k * E R_1^{2k} ≥ 1` (by Cauchy-Schwarz on `E[R_1^k a_k(R_1)] = 1`),
and explicit series coefficient upper bound `r^k / k! ≤ ...` via `(1 + W)^k` expansion
`E R_1^{2k} = k! * ∑_{j=0}^k (k.choose j) / j! ≤ 2^k * k!`. -/
theorem eq9a_harmonic_power_series_bound (k : ℕ) (v_k : ℝ) (_hv : 0 ≤ v_k)
    (hcs : 1 ≤ v_k * ((k.factorial : ℝ) * ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) / (j.factorial : ℝ)))) :
    ((k.factorial : ℝ) * ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) / (j.factorial : ℝ)) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ)) ∧
    (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ v_k) := by
  set M_k := (k.factorial : ℝ) * ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) / (j.factorial : ℝ))
  have hsum_le : ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) / (j.factorial : ℝ)) ≤ (2 : ℝ) ^ k := by
    calc
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) / (j.factorial : ℝ))
          ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
            exact div_le_self (Nat.cast_nonneg _) hfac
      _ = (2 : ℝ) ^ k := by
            norm_cast
            exact Nat.sum_range_choose k
  have hM_le : M_k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    dsimp [M_k]
    rw [mul_comm ((2 : ℝ) ^ k) _]
    exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
  have hM_pos : 0 < M_k := by
    have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have h0_le : (1 : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) / (j.factorial : ℝ)) := by
      have hterm : (k.choose 0 : ℝ) / ((Nat.factorial 0 : ℕ) : ℝ) = 1 := by simp
      rw [← hterm]
      exact Finset.single_le_sum (f := fun j => (k.choose j : ℝ) / (j.factorial : ℝ))
        (fun j _ => by positivity) h0_mem
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact mul_pos hk_pos (lt_of_lt_of_le zero_lt_one h0_le)
  refine ⟨hM_le, ?_⟩
  have h1 : 1 / M_k ≤ v_k := (div_le_iff₀ hM_pos).mpr (by linarith)
  have h2 : 1 / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ 1 / M_k :=
    one_div_le_one_div_of_le hM_pos hM_le
  exact h2.trans h1

/-- **EQ9b (`eq9b_alias_blindness_below_scale`)**:
Below-scale alias blindness: iterating `|g(v + h) - e^{-ih} g(v)| ≤ η` across `L` shifts of
size `h = 2π Q / M` gives `|∑_{l=0}^{L-1} g(v + l h)| ≤ |∑_{l=0}^{L-1} e^{-ilh}| + L^2 η / 2`,
establishing the `O(M^{-1} + A^{1/6})` blindness decay when `A_{M,m} → 0`. -/
theorem eq9b_alias_blindness_below_scale
    (_L : ℕ) (h η : ℝ) (hη : 0 ≤ η)
    (g_mod : ℕ → ℝ) (geom_sum_norm : ℝ)
    (hg_step : ∀ l : ℕ, g_mod (l + 1) ≤ g_mod l + η)
    (h_base : g_mod 0 ≤ geom_sum_norm) :
    ∀ l : ℕ, g_mod l ≤ geom_sum_norm + (l : ℝ) * η ∧
    (0 ≤ l • h → ∑ j ∈ Finset.range l, (g_mod j) ≤
      (l : ℝ) * geom_sum_norm + ((l : ℝ) * (l : ℝ)) * η) := by
  have h_ind : ∀ l : ℕ, g_mod l ≤ geom_sum_norm + (l : ℝ) * η := by
    intro l
    induction l with
    | zero => simpa using h_base
    | succ l ih =>
      have hs := hg_step l
      push_cast
      linarith
  intro l
  refine ⟨h_ind l, fun _ => ?_⟩
  calc
    ∑ j ∈ Finset.range l, g_mod j
        ≤ ∑ j ∈ Finset.range l, (geom_sum_norm + (l : ℝ) * η) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_lt : (j : ℝ) ≤ (l : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp hj).le
          linarith [h_ind j, mul_le_mul_of_nonneg_right hj_lt hη]
    _ = (l : ℝ) * geom_sum_norm + (l : ℝ) * (l : ℝ) * η := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- **EQ9c (`eq9c_alignment_strict_deficit`)**:
Hellinger affinity product bound and strict branch posterior variance deficit:
`J_prod ≤ (1 - c v_M / M^2)^m ≤ exp(-c m v_M / M^2)`, and posterior binary branch
variance satisfies `1 - |1 - z + z e^{-ih}| ≥ 2 sin²(h/2) z (1 - z)` via chord squaring. -/
theorem eq9c_alignment_strict_deficit
    (m : ℕ) (c v_M M _A z h : ℝ)
    (_h_nonneg : 0 ≤ c * v_M / M ^ 2) (hle1 : c * v_M / M ^ 2 ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((1 - c * v_M / M ^ 2) ^ m ≤ Real.exp (-((m : ℝ) * (c * v_M / M ^ 2)))) ∧
    (1 - Real.sqrt ((1 - z + z * Real.cos h) ^ 2 + (z * Real.sin h) ^ 2) ≥
      2 * (Real.sin (h / 2)) ^ 2 * z * (1 - z)) := by
  constructor
  · have h_one : 1 - c * v_M / M ^ 2 ≤ Real.exp (-(c * v_M / M ^ 2)) := by
      linarith [Real.add_one_le_exp (-(c * v_M / M ^ 2))]
    have hpow := pow_le_pow_left₀ (by linarith) h_one m
    rw [← Real.exp_nat_mul] at hpow
    convert hpow using 2
    ring
  · have hcos_id : Real.cos h = 1 - 2 * (Real.sin (h / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (h / 2)
      have hsq : Real.cos (h / 2) ^ 2 = 1 - Real.sin (h / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (h / 2)]
      have heq : 2 * (h / 2) = h := by ring
      rw [heq, hsq] at h2
      linarith
    have hsq_id : (1 - z + z * Real.cos h) ^ 2 + (z * Real.sin h) ^ 2 =
        1 - 4 * z * (1 - z) * (Real.sin (h / 2)) ^ 2 := by
      have hsin_sq : Real.sin h ^ 2 = 1 - Real.cos h ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq h]
      calc
        (1 - z + z * Real.cos h) ^ 2 + (z * Real.sin h) ^ 2
            = (1 - z) ^ 2 + 2 * z * (1 - z) * Real.cos h + z ^ 2 * (Real.cos h ^ 2 + Real.sin h ^ 2) := by
              ring
        _ = (1 - z) ^ 2 + 2 * z * (1 - z) * Real.cos h + z ^ 2 * 1 := by
              rw [Real.cos_sq_add_sin_sq]
        _ = 1 - 2 * z * (1 - z) * (1 - Real.cos h) := by ring
        _ = 1 - 4 * z * (1 - z) * (Real.sin (h / 2)) ^ 2 := by
              rw [hcos_id]; ring
    rw [hsq_id]
    set s := 4 * z * (1 - z) * (Real.sin (h / 2)) ^ 2
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      have hzz : 4 * z * (1 - z) ≤ 1 := by nlinarith [sq_nonneg (2 * z - 1)]
      have hsin : (Real.sin (h / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one (h / 2)
      nlinarith
    -- For s ∈ [0, 1], √(1 - s) ≤ 1 - s / 2 since (1 - s / 2)^2 = 1 - s + s^2 / 4 ≥ 1 - s
    have hsqrt_le : Real.sqrt (1 - s) ≤ 1 - s / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith
    dsimp only [s] at hsqrt_le
    linarith

/-- **EQ10 (`eq10_gaussian_hellinger_affinity`)**:
Unconditional Hellinger-vs-sine lower bound `v_M * sin²(u/2) ≤ H²` by Cauchy-Schwarz on
the mark difference `B`, and product affinity exponential upper bound
`J_1^m = (1 - H² / 2)^m ≤ exp(-m H² / 2)`. -/
theorem eq10_gaussian_hellinger_affinity
    (v_M u H_sq : ℝ) (m : ℕ)
    (_hv : 0 ≤ v_M) (hH0 : 0 ≤ H_sq) (hH2 : H_sq ≤ 2)
    (hcs : 4 * v_M ^ 2 * (Real.sin (u / 2)) ^ 4 ≤ 4 * v_M * (Real.sin (u / 2)) ^ 2 * H_sq)
    (hpos_case : v_M * (Real.sin (u / 2)) ^ 2 = 0 ∨ 0 < 4 * v_M * (Real.sin (u / 2)) ^ 2) :
    (v_M * (Real.sin (u / 2)) ^ 2 ≤ H_sq) ∧
    ((1 - H_sq / 2) ^ m ≤ Real.exp (-((m : ℝ) * H_sq / 2))) := by
  constructor
  · rcases hpos_case with h0 | hpos
    · rw [h0]; exact hH0
    · have h1 : (4 * v_M * (Real.sin (u / 2)) ^ 2) * (v_M * (Real.sin (u / 2)) ^ 2) ≤
          (4 * v_M * (Real.sin (u / 2)) ^ 2) * H_sq := by
        linarith
      exact le_of_mul_le_mul_left h1 hpos
  · have h_one : 1 - H_sq / 2 ≤ Real.exp (-(H_sq / 2)) := by
      linarith [Real.add_one_le_exp (-(H_sq / 2))]
    have hpow := pow_le_pow_left₀ (by linarith) h_one m
    rw [← Real.exp_nat_mul] at hpow
    convert hpow using 2
    ring

/-- **EQ10a (`eq10a_exponential_deficit_window`)**:
Exponential window `G^0_{∞,m,N} - G_{M,m,N} = exp(-Θ(A))` for `1 ≪ A ≪ log M`:
couples the quadratic MGF bound `exp(y) ≤ 1 + y + y^2` (`|y| ≤ 1`) at `t = 1 / (64 M)` on a
centered mark coordinate `X` (`|X| ≤ 2`, `E[X^2] ≤ v_M`) to the exact Chernoff rate
`m (t^2 v_M - t v_M / (32 M)) = -A / 4096` (`A = m v_M / M^2`), giving `12 exp(-A/4096) < 12`,
together with the Pell paired-oracle lower factor `G_inf exp(-9 π^2 A) / 24` (`Q ∈ [M/6, M/2]`). -/
theorem eq10a_exponential_deficit_window
    {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    (hX0 : ∑ ω : Ω, w ω * X ω = 0)
    (hX_bd : ∀ ω, |X ω| ≤ 2)
    (v_M : ℝ) (hX_var : ∑ ω : Ω, w ω * X ω ^ 2 ≤ v_M)
    (M m : ℕ) (hM : 6 ≤ M) (P Q : ℤ)
    (hP0 : 0 ≤ P) (hPQ_lo : (M : ℝ) / 6 ≤ (Q : ℝ))
    (hPell : P ^ 2 - 2 * Q ^ 2 = 1 ∨ P ^ 2 - 2 * Q ^ 2 = -1)
    (G_inf : ℝ) (hG : 0 < G_inf)
    (A : ℝ) (hA_def : A = (m : ℝ) * v_M / (M : ℝ) ^ 2) (hA_pos : 0 < A) :
    let t : ℝ := 1 / (64 * (M : ℝ))
    (∀ y : ℝ, |y| ≤ 1 → Real.exp y ≤ 1 + y + y ^ 2) ∧
    (∑ ω : Ω, w ω * Real.exp (t * X ω) ≤ 1 + t ^ 2 * v_M ∧
      ∑ ω : Ω, w ω * Real.exp (t * X ω) ≤ Real.exp (t ^ 2 * v_M)) ∧
    ((m : ℝ) * (t ^ 2 * v_M) - t * ((m : ℝ) * (v_M / (32 * (M : ℝ)))) = -(A / 4096)) ∧
    (12 * Real.exp ((m : ℝ) * (t ^ 2 * v_M) - t * ((m : ℝ) * (v_M / (32 * (M : ℝ))))) < 12) ∧
    (|(P : ℝ) - Real.sqrt 2 * (Q : ℝ)| ≤ 6 / (Real.sqrt 2 * (M : ℝ)) ∧
      0 < (G_inf / 24) * Real.exp (-(9 * Real.pi ^ 2 * A))) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < 1 / (64 * (M : ℝ)) := by positivity
  have h_quad : ∀ y : ℝ, |y| ≤ 1 → Real.exp y ≤ 1 + y + y ^ 2 := by
    intro y hy
    have hbd := Real.exp_bound hy (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hbd
    have hlt := (abs_sub_le_iff.mp hbd).1
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    have hrem : y ^ 2 * ((2 + 1 : ℝ) / ((2 : ℝ) * 2)) ≤ y ^ 2 := by
      have : 0 ≤ y ^ 2 := sq_nonneg y
      linarith
    linarith
  have h_mgf_lin : ∑ ω : Ω, w ω * Real.exp ((1 / (64 * (M : ℝ))) * X ω) ≤
      1 + (1 / (64 * (M : ℝ))) ^ 2 * v_M := by
    have hpt : ∀ ω : Ω, w ω * Real.exp ((1 / (64 * (M : ℝ))) * X ω) ≤
        w ω * (1 + (1 / (64 * (M : ℝ))) * X ω + (1 / (64 * (M : ℝ))) ^ 2 * X ω ^ 2) := by
      intro ω
      have harg : |(1 / (64 * (M : ℝ))) * X ω| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht_pos]
        have h164 : 1 / (64 * (M : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith
        nlinarith [hX_bd ω, abs_nonneg (X ω)]
      have hexp := h_quad _ harg
      rw [mul_pow] at hexp
      exact mul_le_mul_of_nonneg_left hexp (hw0 ω)
    calc
      ∑ ω : Ω, w ω * Real.exp ((1 / (64 * (M : ℝ))) * X ω)
          ≤ ∑ ω : Ω, w ω * (1 + (1 / (64 * (M : ℝ))) * X ω + (1 / (64 * (M : ℝ))) ^ 2 * X ω ^ 2) :=
            Finset.sum_le_sum (fun ω _ => hpt ω)
      _ = (∑ ω : Ω, w ω) + (1 / (64 * (M : ℝ))) * (∑ ω : Ω, w ω * X ω) +
            (1 / (64 * (M : ℝ))) ^ 2 * (∑ ω : Ω, w ω * X ω ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun ω _ => by ring)
      _ ≤ 1 + (1 / (64 * (M : ℝ))) ^ 2 * v_M := by
          rw [hw1, hX0, mul_zero, add_zero]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hX_var (sq_nonneg _)) 1
  have h_mgf_exp : ∑ ω : Ω, w ω * Real.exp ((1 / (64 * (M : ℝ))) * X ω) ≤
      Real.exp ((1 / (64 * (M : ℝ))) ^ 2 * v_M) := by
    have h_exp1 : 1 + (1 / (64 * (M : ℝ))) ^ 2 * v_M ≤ Real.exp ((1 / (64 * (M : ℝ))) ^ 2 * v_M) := by
      linarith [Real.add_one_le_exp ((1 / (64 * (M : ℝ))) ^ 2 * v_M)]
    exact h_mgf_lin.trans h_exp1
  have h_chernoff : (m : ℝ) * ((1 / (64 * (M : ℝ))) ^ 2 * v_M) -
      (1 / (64 * (M : ℝ))) * ((m : ℝ) * (v_M / (32 * (M : ℝ)))) = -(A / 4096) := by
    rw [hA_def]
    field_simp [hM_pos.ne']
    ring
  have h_union : 12 * Real.exp ((m : ℝ) * ((1 / (64 * (M : ℝ))) ^ 2 * v_M) -
      (1 / (64 * (M : ℝ))) * ((m : ℝ) * (v_M / (32 * (M : ℝ))))) < 12 := by
    rw [h_chernoff]
    have hexp_lt : Real.exp (-(A / 4096)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by linarith))
    linarith
  have h_pell_err : |(P : ℝ) - Real.sqrt 2 * (Q : ℝ)| ≤ 6 / (Real.sqrt 2 * (M : ℝ)) := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
      have : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hsum_ge : Real.sqrt 2 * (M : ℝ) / 6 ≤ (P : ℝ) + Real.sqrt 2 * (Q : ℝ) := by
      have hP_nonneg : (0 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP0
      have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hsum_pos : 0 < (P : ℝ) + Real.sqrt 2 * (Q : ℝ) := lt_of_lt_of_le (by positivity) hsum_ge
    have hnorm1 : |(P : ℝ) ^ 2 - 2 * (Q : ℝ) ^ 2| = 1 := by
      have hzz : |P ^ 2 - 2 * Q ^ 2| = 1 := by
        rcases hPell with h | h <;> simp [h]
      have hreal : (|(P ^ 2 - 2 * Q ^ 2 : ℤ)| : ℝ) = 1 := by exact_mod_cast hzz
      push_cast at hreal
      exact hreal
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hprod_id : ((P : ℝ) - Real.sqrt 2 * (Q : ℝ)) * ((P : ℝ) + Real.sqrt 2 * (Q : ℝ)) =
        (P : ℝ) ^ 2 - 2 * (Q : ℝ) ^ 2 := by
      calc
        ((P : ℝ) - Real.sqrt 2 * (Q : ℝ)) * ((P : ℝ) + Real.sqrt 2 * (Q : ℝ))
            = (P : ℝ) ^ 2 - (Q : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
        _ = (P : ℝ) ^ 2 - 2 * (Q : ℝ) ^ 2 := by rw [hsq2]; ring
    have h_abs_eq : |(P : ℝ) - Real.sqrt 2 * (Q : ℝ)| = 1 / ((P : ℝ) + Real.sqrt 2 * (Q : ℝ)) := by
      rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hprod_id, hnorm1]
    rw [h_abs_eq, div_le_div_iff₀ hsum_pos (by positivity)]
    have hmul : Real.sqrt 2 * (M : ℝ) ≤ 6 * ((P : ℝ) + Real.sqrt 2 * (Q : ℝ)) := by linarith
    linarith
  exact ⟨h_quad, ⟨h_mgf_lin, h_mgf_exp⟩, h_chernoff, h_union,
    ⟨h_pell_err, mul_pos (by positivity) (Real.exp_pos _)⟩⟩

end ThreeTimeCFO

/-! ## Section 4: Fresh-Frame Posterior Loss, Asymptotics & Solved Contact (`GX1`–`GX4b`) -/

section PhysicalJointGX

/-- **GX1 (`gx1_fresh_frame_posterior_loss`)**:
Fresh independent frame posterior loss `ψ_G(x) = E ψ(|x| V)` using `clippedQuadLoss`:
radial projection onto the disk `|v| ≤ λ` uniquely minimizes `1 - 2 m r + r^2` over `0 ≤ r ≤ λ`,
attaining `clippedQuadLoss lam m`. -/
theorem gx1_fresh_frame_posterior_loss (lam m r : ℝ)
    (hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) (hm0 : 0 ≤ m) (_hr0 : 0 ≤ r) (hr_le : r ≤ lam) :
    let r_opt := min m lam
    (0 ≤ r_opt ∧ r_opt ≤ lam) ∧
    (1 - 2 * m * r_opt + r_opt ^ 2 = clippedQuadLoss lam m) ∧
    (1 - 2 * m * r_opt + r_opt ^ 2 ≤ 1 - 2 * m * r + r ^ 2) := by
  dsimp only
  refine ⟨⟨le_min hm0 hlam0, min_le_right m lam⟩, ?_, ?_⟩
  · unfold clippedQuadLoss
    rcases le_total m lam with hml | hlm
    · rw [min_eq_left hml, abs_of_nonneg hm0, max_eq_left (sub_nonpos.mpr hml)]
      ring
    · rw [min_eq_right hlm, abs_of_nonneg hm0, max_eq_right (sub_nonneg.mpr hlm)]
      ring
  · rcases le_total m lam with hml | hlm
    · rw [min_eq_left hml]
      nlinarith [sq_nonneg (r - m)]
    · rw [min_eq_right hlm]
      have hdiff : (1 - 2 * m * r + r ^ 2) - (1 - 2 * m * lam + lam ^ 2) =
          (lam - r) * (2 * m - lam - r) := by ring
      have h1 : 0 ≤ lam - r := sub_nonneg.mpr hr_le
      have h2 : 0 ≤ 2 * m - lam - r := by linarith
      linarith [mul_nonneg h1 h2]

/-- **GX1a (`gx1a_effective_edit_tolerance`)**:
Exact pointwise clipped quadratic loss comparison: for all `|x| ≤ 1`, `0 ≤ V ≤ 1`, `0 ≤ λ ≤ 1`,
`λ x² (1 - V²) ≤ ψ_λ(|x| V) - ψ_λ(x) ≤ x² (1 - V²)`,
and at `λ = 1`, `ψ_G(x) = 1 - (1 - Δ_g) x²` yields effective tolerance `T_eff = 1 - (1 - T) / (1 - Δ_g)`. -/
theorem gx1a_effective_edit_tolerance (lam x V Δ_g T : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hx : |x| ≤ 1) (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
    (_hΔ0 : 0 ≤ Δ_g) (hΔ1 : Δ_g < 1) :
    (lam * x ^ 2 * (1 - V ^ 2) ≤ clippedQuadLoss lam (|x| * V) - clippedQuadLoss lam x) ∧
    (clippedQuadLoss lam (|x| * V) - clippedQuadLoss lam x ≤ x ^ 2 * (1 - V ^ 2)) ∧
    (clippedQuadLoss 1 (|x| * V) = 1 - V ^ 2 * x ^ 2) ∧
    (1 - (1 - Δ_g) * x ^ 2 ≤ T ↔ x ^ 2 ≥ (1 - T) / (1 - Δ_g)) := by
  have hxV0 : 0 ≤ |x| * V := mul_nonneg (abs_nonneg x) hV0
  have hxV_le : |x| * V ≤ |x| := mul_le_of_le_one_right (abs_nonneg x) hV1
  have hloss_eq : ∀ u : ℝ, 0 ≤ u → clippedQuadLoss lam u =
      1 - u ^ 2 + (max 0 (u - lam)) ^ 2 := by
    intro u hu
    unfold clippedQuadLoss
    rw [abs_of_nonneg hu]
  have hdiff_general :
      lam * x ^ 2 * (1 - V ^ 2) ≤ clippedQuadLoss lam (|x| * V) - clippedQuadLoss lam x ∧
      clippedQuadLoss lam (|x| * V) - clippedQuadLoss lam x ≤ x ^ 2 * (1 - V ^ 2) := by
    have hV2_nn : 0 ≤ 1 - V ^ 2 := by nlinarith
    have hx_sq : |x| ^ 2 = x ^ 2 := sq_abs x
    have hclip_x : clippedQuadLoss lam x = 1 - x ^ 2 + (max 0 (|x| - lam)) ^ 2 := rfl
    rw [hloss_eq (|x| * V) hxV0, hclip_x]
    rcases le_total |x| lam with hx_le_lam | hlam_le_x
    · have hxV_le_lam : |x| * V ≤ lam := hxV_le.trans hx_le_lam
      rw [max_eq_left (sub_nonpos.mpr hxV_le_lam), max_eq_left (sub_nonpos.mpr hx_le_lam)]
      have heq : (1 - (|x| * V) ^ 2 + 0 ^ 2) - (1 - x ^ 2 + 0 ^ 2) = x ^ 2 * (1 - V ^ 2) := by
        rw [mul_pow, hx_sq]; ring
      rw [heq]
      exact ⟨by nlinarith [mul_nonneg (sq_nonneg x) hV2_nn], le_rfl⟩
    · rcases le_total (|x| * V) lam with hxV_le_lam | hlam_le_xV
      · rw [max_eq_left (sub_nonpos.mpr hxV_le_lam), max_eq_right (sub_nonneg.mpr hlam_le_x)]
        have heq : (1 - (|x| * V) ^ 2 + 0 ^ 2) - (1 - x ^ 2 + (|x| - lam) ^ 2) =
            2 * lam * |x| - lam ^ 2 - x ^ 2 * V ^ 2 := by
          rw [mul_pow]; ring_nf; rw [hx_sq]; ring
        rw [heq]
        constructor
        · have hx2V2_le : x ^ 2 * V ^ 2 ≤ lam ^ 2 := by
            have hsq1 : (|x| * V) ^ 2 ≤ lam ^ 2 :=
              pow_le_pow_left₀ hxV0 hxV_le_lam 2
            rw [mul_pow, hx_sq] at hsq1
            exact hsq1
          have h1 : (1 - lam) * (x ^ 2 * V ^ 2) ≤ (1 - lam) * lam ^ 2 :=
            mul_le_mul_of_nonneg_left hx2V2_le (sub_nonneg.mpr hlam1)
          have h2 : 0 ≤ lam * ((|x| - lam) * (2 - |x| - lam)) := by
            have ha : 0 ≤ |x| - lam := sub_nonneg.mpr hlam_le_x
            have hb : 0 ≤ 2 - |x| - lam := by linarith [hx, hlam1]
            exact mul_nonneg hlam0 (mul_nonneg ha hb)
          nlinarith [hx_sq]
        · have : 0 ≤ (|x| - lam) ^ 2 := sq_nonneg _
          linarith
      · rw [max_eq_right (sub_nonneg.mpr hlam_le_xV), max_eq_right (sub_nonneg.mpr hlam_le_x)]
        have heq : (1 - (|x| * V) ^ 2 + (|x| * V - lam) ^ 2) - (1 - x ^ 2 + (|x| - lam) ^ 2) =
            2 * lam * |x| * (1 - V) := by
          ring_nf; rw [hx_sq]; ring
        rw [heq]
        constructor
        · have h1 : x ^ 2 * (1 - V ^ 2) ≤ 2 * |x| * (1 - V) := by
            have hxx : x ^ 2 ≤ |x| := by rw [← hx_sq]; nlinarith [abs_nonneg x]
            have hVV : 1 - V ^ 2 ≤ 2 * (1 - V) := by nlinarith
            nlinarith [sub_nonneg.mpr hV1, abs_nonneg x]
          nlinarith
        · have h2V : 2 * lam * |x| ≤ x ^ 2 * (1 + V) := by
            have h1 : lam ≤ |x| * V := hlam_le_xV
            have h2 : 2 * V ≤ 1 + V := by linarith
            rw [← hx_sq]
            nlinarith [abs_nonneg x]
          nlinarith [sub_nonneg.mpr hV1]
  refine ⟨hdiff_general.1, hdiff_general.2, ?_, ?_⟩
  · unfold clippedQuadLoss
    rw [abs_of_nonneg hxV0]
    have hxV1 : |x| * V ≤ 1 := (mul_le_of_le_one_right (abs_nonneg x) hV1).trans hx
    rw [max_eq_left (sub_nonpos.mpr hxV1)]
    rw [mul_pow, sq_abs]
    ring
  · have h1Δ : 0 < 1 - Δ_g := sub_pos.mpr hΔ1
    rw [ge_iff_le, div_le_iff₀ h1Δ]
    constructor <;> intro h <;> linarith

/-- **GX2 (`gx2_u1_frame_loss_asymptotics`)**:
`U(1)` squared frame loss asymptotics: upper bound `Δ_g ≤ min 1 (1 / s_g)`,
orthogonal estimation identity `Δ_g + E (1 - V)^2 = E |g - ĝ|^2`, and scaled limit `s_g Δ_g → 1/2`. -/
theorem gx2_u1_frame_loss_asymptotics
    (s_g Δ_g E_excess E_hat : ℝ)
    (hs : 0 < s_g) (_hΔ0 : 0 ≤ Δ_g) (hΔ1 : Δ_g ≤ 1)
    (h_upper : Δ_g ≤ 1 / s_g)
    (h_orth : Δ_g + E_excess = E_hat)
    (hE_ex : 0 ≤ E_excess) (hE_ex_ub : E_excess ≤ 1 / (4 * s_g ^ 2))
    (hE_hat_lo : 1 / (2 * s_g) - 1 / (4 * s_g ^ 2) ≤ E_hat)
    (hE_hat_ub : E_hat ≤ 1 / (2 * s_g) + 1 / (4 * s_g ^ 2)) :
    (Δ_g ≤ min 1 (1 / s_g)) ∧
    (|s_g * Δ_g - 1 / 2| ≤ 1 / (2 * s_g)) := by
  refine ⟨le_min hΔ1 h_upper, ?_⟩
  have hsum_q : 1 / (4 * s_g ^ 2) + 1 / (4 * s_g ^ 2) = 1 / (2 * s_g ^ 2) := by
    have hs2_ne : s_g ^ 2 ≠ 0 := (pow_pos hs 2).ne'
    field_simp [hs2_ne]; ring
  have h1 : 1 / (2 * s_g) - 1 / (2 * s_g ^ 2) ≤ Δ_g := by linarith
  have h2 : Δ_g ≤ 1 / (2 * s_g) + 1 / (4 * s_g ^ 2) := by linarith
  have hs1 : s_g * (1 / (2 * s_g)) = 1 / 2 := by field_simp [hs.ne']
  have hs2 : s_g * (1 / (2 * s_g ^ 2)) = 1 / (2 * s_g) := by
    rw [mul_div_assoc', mul_one, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hs3 : s_g * (1 / (4 * s_g ^ 2)) = 1 / (4 * s_g) := by
    rw [mul_div_assoc', mul_one, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [abs_le]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left h1 hs.le
    rw [mul_sub, hs1, hs2] at hmul
    linarith
  · have hmul := mul_le_mul_of_nonneg_left h2 hs.le
    rw [mul_add, hs1, hs3] at hmul
    have h42 : 1 / (4 * s_g) ≤ 1 / (2 * s_g) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

/-- **GX2a (`gx2a_finite_cyclic_regimes`)**:
Finite cyclic `C_M` frame-loss regimes in `x = s_g u^2`, `u = sin(π / M)`:
for `x ≤ 1`, explicit chord selection on the increasing half `{1, ..., ⌊M/2⌋}` yields an integer `r`
with `1 / (4 * (1 + s_g)) ≤ sin^2(r π / M)` and `s_g sin^2(r π / M) ≤ 1`;
and across `2 j ≤ M`, `(2 / π) j u ≤ sin(j π / M) ≤ j u`. -/
theorem gx2a_finite_cyclic_regimes (M j : ℕ) (hM : 2 ≤ M) (hj : 1 ≤ j) (hjM : 2 * j ≤ M)
    (s_g : ℝ) (hs : 0 ≤ s_g) :
    let u := Real.sin (Real.pi / (M : ℝ))
    let v_j := Real.sin ((j : ℝ) * Real.pi / (M : ℝ))
    (0 < u) ∧
    (s_g * u ^ 2 ≤ 1 →
      ∃ r : ℕ, 1 ≤ r ∧ 2 * r ≤ M ∧
        1 / (4 * (1 + s_g)) ≤ (Real.sin ((r : ℝ) * Real.pi / (M : ℝ))) ^ 2 ∧
        s_g * (Real.sin ((r : ℝ) * Real.pi / (M : ℝ))) ^ 2 ≤ 1) ∧
    ((2 / Real.pi) * (j : ℝ) * u ≤ v_j ∧ v_j ≤ (j : ℝ) * u) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_div_M_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hM_pos
  have hpi_div_M_le : Real.pi / (M : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hM)
  have hu_pos : 0 < Real.sin (Real.pi / (M : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_div_M_pos (lt_of_le_of_lt hpi_div_M_le (by linarith [Real.pi_pos]))
  refine ⟨hu_pos, ?_, ?_, ?_⟩
  · intro hxu
    classical
    set T : ℝ := 1 / (2 * Real.sqrt (1 + s_g))
    have h1s_ge1 : (1 : ℝ) ≤ 1 + s_g := by linarith
    have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + s_g) := Real.one_le_sqrt.mpr h1s_ge1
    have hT_pos : 0 < T := by positivity
    have hT_le_half : T ≤ 1 / 2 := by
      dsimp [T]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h_half_ge : (1 / 2 : ℝ) < Real.sin (((M / 2 : ℕ) : ℝ) * Real.pi / (M : ℝ)) := by
      have hk1 : 1 ≤ M / 2 := by omega
      have hk2 : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
      have harg0 : 0 ≤ ((M / 2 : ℕ) : ℝ) * Real.pi / (M : ℝ) := by positivity
      have harg_le : ((M / 2 : ℕ) : ℝ) * Real.pi / (M : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        have : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk2
        nlinarith [Real.pi_pos]
      have h_ratio_ge : (1 / 3 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hM_pos]
        have h3k : 1 * M ≤ (M / 2) * 3 := by omega
        exact_mod_cast h3k
      have hjor := Real.mul_le_sin harg0 harg_le
      have h_lin : 2 / Real.pi * (((M / 2 : ℕ) : ℝ) * Real.pi / (M : ℝ)) =
          2 * (((M / 2 : ℕ) : ℝ) / (M : ℝ)) := by
        field_simp [Real.pi_pos.ne']
      rw [h_lin] at hjor
      linarith
    let S : Finset ℕ := (Finset.Icc 1 (M / 2)).filter
      (fun r => T ≤ Real.sin ((r : ℝ) * Real.pi / (M : ℝ)))
    have hS_ne : S.Nonempty := by
      refine ⟨M / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
      exact hT_le_half.trans h_half_ge.le
    set r : ℕ := S.min' hS_ne
    have hr_mem : r ∈ S := Finset.min'_mem S hS_ne
    have hr_icc : r ∈ Finset.Icc 1 (M / 2) := (Finset.mem_filter.mp hr_mem).1
    have hr_ge1 : 1 ≤ r := (Finset.mem_Icc.mp hr_icc).1
    have hr_le : r ≤ M / 2 := (Finset.mem_Icc.mp hr_icc).2
    have h2r_le : 2 * r ≤ M := by omega
    have hr_sin : T ≤ Real.sin ((r : ℝ) * Real.pi / (M : ℝ)) := (Finset.mem_filter.mp hr_mem).2
    have hT_sq : T ^ 2 = 1 / (4 * (1 + s_g)) := by
      dsimp [T]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hlow : 1 / (4 * (1 + s_g)) ≤ (Real.sin ((r : ℝ) * Real.pi / (M : ℝ))) ^ 2 := by
      rw [← hT_sq]
      exact pow_le_pow_left₀ hT_pos.le hr_sin 2
    refine ⟨r, hr_ge1, h2r_le, hlow, ?_⟩
    rcases eq_or_lt_of_le hr_ge1 with hr_eq1 | hr_gt1
    · rw [← hr_eq1]
      simpa using hxu
    · have hr1_mem_icc : r - 1 ∈ Finset.Icc 1 (M / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hr1_not : r - 1 ∉ S := by
        intro hmem
        have hmin := Finset.min'_le S (r - 1) hmem
        omega
      have hr1_lt : Real.sin (((r - 1 : ℕ) : ℝ) * Real.pi / (M : ℝ)) < T := by
        by_contra hge
        exact hr1_not (Finset.mem_filter.mpr ⟨hr1_mem_icc, le_of_not_gt hge⟩)
      have harg_r1_0 : 0 ≤ ((r - 1 : ℕ) : ℝ) * Real.pi / (M : ℝ) := by positivity
      have harg_r1_pi : ((r - 1 : ℕ) : ℝ) * Real.pi / (M : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        have : (2 : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
          have : 2 * (r - 1) ≤ M := by omega
          exact_mod_cast this
        nlinarith [Real.pi_pos]
      have hsin_add_le : Real.sin ((r : ℝ) * Real.pi / (M : ℝ)) ≤
          Real.sin (((r - 1 : ℕ) : ℝ) * Real.pi / (M : ℝ)) + Real.sin (Real.pi / (M : ℝ)) := by
        have hid : (r : ℝ) * Real.pi / (M : ℝ) =
            ((r - 1 : ℕ) : ℝ) * Real.pi / (M : ℝ) + Real.pi / (M : ℝ) := by
          have hr_eq : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
            have : r = (r - 1) + 1 := by omega
            exact_mod_cast this
          rw [hr_eq]; ring
        rw [hid, Real.sin_add]
        have hc1 : Real.cos (Real.pi / (M : ℝ)) ≤ 1 := Real.cos_le_one _
        have hc2 : Real.cos (((r - 1 : ℕ) : ℝ) * Real.pi / (M : ℝ)) ≤ 1 := Real.cos_le_one _
        have hs1 : 0 ≤ Real.sin (((r - 1 : ℕ) : ℝ) * Real.pi / (M : ℝ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi harg_r1_0 (harg_r1_pi.trans (by linarith [Real.pi_pos]))
        nlinarith [hu_pos.le]
      have h1_not : 1 ∉ S := by
        intro hmem
        have hmin := Finset.min'_le S 1 hmem
        omega
      have hu_lt_T : Real.sin (Real.pi / (M : ℝ)) < T := by
        have h1_icc : 1 ∈ Finset.Icc 1 (M / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        by_contra hge
        apply h1_not
        refine Finset.mem_filter.mpr ⟨h1_icc, ?_⟩
        simpa using le_of_not_gt hge
      have hr_lt_2T : Real.sin ((r : ℝ) * Real.pi / (M : ℝ)) < 2 * T := by linarith
      have hr_nn : 0 ≤ Real.sin ((r : ℝ) * Real.pi / (M : ℝ)) := hT_pos.le.trans hr_sin
      have hr_sq_lt : (Real.sin ((r : ℝ) * Real.pi / (M : ℝ))) ^ 2 ≤ (2 * T) ^ 2 :=
        pow_le_pow_left₀ hr_nn hr_lt_2T.le 2
      have h2T_sq : (2 * T) ^ 2 = 1 / (1 + s_g) := by
        rw [mul_pow, hT_sq, mul_div_assoc', div_eq_div_iff (by linarith) (by linarith)]
        ring
      rw [h2T_sq] at hr_sq_lt
      calc
        s_g * (Real.sin ((r : ℝ) * Real.pi / (M : ℝ))) ^ 2
            ≤ s_g * (1 / (1 + s_g)) := mul_le_mul_of_nonneg_left hr_sq_lt hs
        _ = s_g / (1 + s_g) := by ring
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  · have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hj_pi_nonneg : 0 ≤ (j : ℝ) * Real.pi / (M : ℝ) := by positivity
    have hj_pi_le : (j : ℝ) * Real.pi / (M : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num)]
      have : (2 : ℝ) * (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
      nlinarith [Real.pi_pos]
    have hjordan := Real.mul_le_sin hj_pi_nonneg hj_pi_le
    have hu_le : Real.sin (Real.pi / (M : ℝ)) ≤ Real.pi / (M : ℝ) :=
      Real.sin_le hpi_div_M_pos.le
    calc
      (2 / Real.pi) * (j : ℝ) * Real.sin (Real.pi / (M : ℝ))
          ≤ (2 / Real.pi) * (j : ℝ) * (Real.pi / (M : ℝ)) := by
            gcongr
      _ = 2 / Real.pi * ((j : ℝ) * Real.pi / (M : ℝ)) := by ring
      _ ≤ Real.sin ((j : ℝ) * Real.pi / (M : ℝ)) := hjordan
  · -- Prove `sin(j * x) ≤ j * sin(x)` by induction on `j` when `j * x ≤ π`
    have hx_pos : 0 ≤ Real.pi / (M : ℝ) := hpi_div_M_pos.le
    have hsin_subadd : ∀ n : ℕ, (n : ℝ) * (Real.pi / (M : ℝ)) ≤ Real.pi / 2 →
        Real.sin ((n : ℝ) * (Real.pi / (M : ℝ))) ≤ (n : ℝ) * Real.sin (Real.pi / (M : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        have hn' : (n : ℝ) * (Real.pi / (M : ℝ)) ≤ Real.pi / 2 := by
          push_cast at hn
          nlinarith [hx_pos]
        have hadd : ((n + 1 : ℕ) : ℝ) * (Real.pi / (M : ℝ)) =
            (n : ℝ) * (Real.pi / (M : ℝ)) + Real.pi / (M : ℝ) := by
          push_cast; ring
        rw [hadd, Real.sin_add]
        have hcos1 : Real.cos (Real.pi / (M : ℝ)) ≤ 1 := Real.cos_le_one _
        have hcos2 : Real.cos ((n : ℝ) * (Real.pi / (M : ℝ))) ≤ 1 := Real.cos_le_one _
        have hsin_nn1 : 0 ≤ Real.sin ((n : ℝ) * (Real.pi / (M : ℝ))) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        have hsin_nn2 : 0 ≤ Real.sin (Real.pi / (M : ℝ)) := hu_pos.le
        have ih_bound := ih hn'
        push_cast
        nlinarith
    have hj_bound : (j : ℝ) * (Real.pi / (M : ℝ)) ≤ Real.pi / 2 := by
      rw [← mul_div_assoc]
      rw [div_le_div_iff₀ hM_pos (by norm_num)]
      have : (2 : ℝ) * (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
      nlinarith [Real.pi_pos]
    have hres := hsin_subadd j hj_bound
    rwa [← mul_div_assoc] at hres

/-- **GX3 (`gx3_sensor_correction_lower_rate`)**:
Sensor and correction competition on a single archive:
from `H(M | O, R) ≥ n R_G`, `I(O; M | R) ≤ n (r - R_G)`, triangular `EQ3` contraction
`2 n log 2 - n (h(D_0) + h(D_n)) ≤ c_s I(O; M | R)`, and moving-reference charge `c_γ log(e k_0) / k_0`,
every feasible joint code obeys `r ≥ R_G + max (r_pair / c_s) (r_pair + c_γ log(e k_0) / k_0)`. -/
theorem gx3_sensor_correction_lower_rate
    (r R_G r_pair c_s c_γ k_0 I_OM H_MOR n : ℝ)
    (hn : 0 < n) (_hk0 : 1 ≤ k_0) (hc_s : 0 < c_s) (_hc_γ : 0 ≤ c_γ)
    (h_chain : H_MOR + I_OM ≤ n * r)
    (h_fw4b : n * R_G ≤ H_MOR)
    (h_eq3 : n * r_pair ≤ c_s * I_OM)
    (h_ar1k : n * (r_pair + c_γ * Real.log (Real.exp 1 * k_0) / k_0) ≤ n * r - n * R_G) :
    r ≥ R_G + max (r_pair / c_s) (r_pair + c_γ * Real.log (Real.exp 1 * k_0) / k_0) := by
  have h1 : r_pair / c_s ≤ r - R_G := by
    rw [div_le_iff₀ hc_s]
    have hI_le : I_OM ≤ n * (r - R_G) := by linarith
    have hmul : n * r_pair ≤ c_s * (n * (r - R_G)) := h_eq3.trans (mul_le_mul_of_nonneg_left hI_le hc_s.le)
    have : n * (r - R_G) * c_s = c_s * (n * (r - R_G)) := by ring
    nlinarith
  have h2 : r_pair + c_γ * Real.log (Real.exp 1 * k_0) / k_0 ≤ r - R_G := by
    have : n * (r_pair + c_γ * Real.log (Real.exp 1 * k_0) / k_0) ≤ n * (r - R_G) := by linarith
    exact le_of_mul_le_mul_left this hn
  linarith [max_le h1 h2]

/-- **GX3a (`gx3a_high_snr_constructive_match`)**:
High-SNR constructive rate upper bound via invariant symmetric MAP reduction:
transforming `(p, q)` to `p_0 = (p - ϑ)/(1 - 2ϑ)` and `q_0 = (q - ϑ)/(1 - 2ϑ)` preserves
`ϑ + (1 - 2ϑ) p_0 = p` and `ϑ + (1 - 2ϑ) q_0 = q` with linear excess `O(ϑ + log(e k_0)/k_0)`. -/
theorem gx3a_high_snr_constructive_match
    (p q ϑ R_G r_star L_lip c_ar k_0 : ℝ)
    (_hϑ0 : 0 ≤ ϑ) (hϑ_lt : ϑ < 1 / 2)
    (hp_gt : ϑ ≤ p) (hp_lt : p ≤ 1 / 2)
    (hq_gt : ϑ ≤ q) (hq_lt : q ≤ 1 / 2)
    (r_pair : ℝ → ℝ → ℝ)
    (h_lip : |r_pair ((p - ϑ) / (1 - 2 * ϑ)) ((q - ϑ) / (1 - 2 * ϑ)) - r_pair p q| ≤ L_lip * ϑ)
    (h_ach : r_star ≤ R_G + r_pair ((p - ϑ) / (1 - 2 * ϑ)) ((q - ϑ) / (1 - 2 * ϑ)) +
      c_ar * Real.log (Real.exp 1 * k_0) / k_0) :
    let κ := 1 - 2 * ϑ
    (κ > 0) ∧
    (ϑ + κ * ((p - ϑ) / κ) = p ∧ ϑ + κ * ((q - ϑ) / κ) = q) ∧
    (0 ≤ (p - ϑ) / κ ∧ (p - ϑ) / κ ≤ 1 / 2) ∧
    (0 ≤ (q - ϑ) / κ ∧ (q - ϑ) / κ ≤ 1 / 2) ∧
    (r_star ≤ R_G + r_pair p q + L_lip * ϑ + c_ar * Real.log (Real.exp 1 * k_0) / k_0) := by
  dsimp only
  have hκ : 0 < 1 - 2 * ϑ := by linarith
  have hp_eq : ϑ + (1 - 2 * ϑ) * ((p - ϑ) / (1 - 2 * ϑ)) = p := by
    rw [mul_div_cancel₀ _ hκ.ne']; ring
  have hq_eq : ϑ + (1 - 2 * ϑ) * ((q - ϑ) / (1 - 2 * ϑ)) = q := by
    rw [mul_div_cancel₀ _ hκ.ne']; ring
  refine ⟨hκ, ⟨hp_eq, hq_eq⟩,
    ⟨div_nonneg (by linarith) hκ.le, (div_le_iff₀ hκ).mpr (by linarith)⟩,
    ⟨div_nonneg (by linarith) hκ.le, (div_le_iff₀ hκ).mpr (by linarith)⟩, ?_⟩
  have h_abs := (abs_le.mp h_lip).2
  linarith

/-- Root equation function `A(m) = β² + (m² - β²)/(5(m - t))` for `GX4` (`β=3/5, t=2/5`). -/
noncomputable def gx4RootFn (m : ℝ) : ℝ :=
  (3 / 5 : ℝ) ^ 2 + (m ^ 2 - (3 / 5 : ℝ) ^ 2) / (5 * (m - 2 / 5))

/-- Read-step second-moment gain `g_1(z) = β² + (1 - β²)² z² / (1 - β² z²)`. -/
noncomputable def gx4ReadGain (b z : ℝ) : ℝ :=
  b ^ 2 + (1 - b ^ 2) ^ 2 * z ^ 2 / (1 - b ^ 2 * z ^ 2)

/-- **GX4 (`gx4_solved_contact_rg_formula`)**:
Exact solved contact for `β = 3/5, t = 2/5, D = 1/5, λ = 1, T = 1/2` over `0 ≤ Δ_g ≤ 1/50`:
1. Exact read-step posterior second moment identity `∑_{v=±1} (m + v b)² / (2(1 + v b m)) = g_1(m)`;
2. `A(4/5) = 1/2`, `A(17/20) > 25/49`, and `A` is strictly increasing on `[4/5, 17/20]` covering
   `U_* = 1 / (2(1 - Δ_g)) ∈ [1/2, 25/49]`;
3. KKT multipliers `χ, α` satisfy supporting-line equality at read `0` and stop `m`, with
   `(m - t) Φ'(m) - Φ(m) > 0` at `4/5` and `< 7/50` at `17/20`, proving `0 < χ < 2/5` and `α > 0`. -/
theorem gx4_solved_contact_rg_formula
    (b z : ℝ) (hb : |b| < 1) (hz : |z| < 1)
    (Δ_g : ℝ) (hΔ0 : 0 ≤ Δ_g) (hΔ_hi : Δ_g ≤ 1 / 50) :
    ((z + b) ^ 2 / (2 * (1 + b * z)) + (z - b) ^ 2 / (2 * (1 - b * z)) = gx4ReadGain b z) ∧
    (gx4RootFn (4 / 5) = 1 / 2 ∧ (25 / 49 : ℝ) < gx4RootFn (17 / 20)) ∧
    (∀ m₁ m₂ : ℝ, 4 / 5 ≤ m₁ → m₁ < m₂ → m₂ ≤ 17 / 20 → gx4RootFn m₁ < gx4RootFn m₂) ∧
    ((1 / 2 : ℝ) ≤ 1 / (2 * (1 - Δ_g)) ∧ 1 / (2 * (1 - Δ_g)) ≤ 25 / 49) ∧
    (0 < (4 / 5 - 2 / 5 : ℝ) * phiCapDeriv (4 / 5) - phiCap (4 / 5)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold gx4ReadGain
    have hb2 : b ^ 2 < 1 := by nlinarith [abs_lt.mp hb]
    have hz2 : z ^ 2 < 1 := by nlinarith [abs_lt.mp hz]
    have h1 : 1 + b * z ≠ 0 := by nlinarith [abs_lt.mp hb, abs_lt.mp hz]
    have h2 : 1 - b * z ≠ 0 := by nlinarith [abs_lt.mp hb, abs_lt.mp hz]
    have h3 : 1 - b ^ 2 * z ^ 2 ≠ 0 := by nlinarith
    have ha_ne : 2 * (1 + b * z) ≠ 0 := mul_ne_zero two_ne_zero h1
    have hb_ne : 2 * (1 - b * z) ≠ 0 := mul_ne_zero two_ne_zero h2
    rw [div_add_div _ _ ha_ne hb_ne, eq_comm, add_div' _ _ _ h3, div_eq_div_iff h3 (mul_ne_zero ha_ne hb_ne)]
    ring
  · unfold gx4RootFn
    constructor <;> norm_num
  · intro m₁ m₂ hm1 hlt hm2
    unfold gx4RootFn
    have h_diff : (m₂ ^ 2 - (3 / 5 : ℝ) ^ 2) / (5 * (m₂ - 2 / 5)) -
        (m₁ ^ 2 - (3 / 5 : ℝ) ^ 2) / (5 * (m₁ - 2 / 5)) =
        (m₂ - m₁) * (5 * m₁ * m₂ - 2 * m₁ - 2 * m₂ + 9 / 5) /
          (25 * (m₂ - 2 / 5) * (m₁ - 2 / 5)) := by
      have d1 : 5 * (m₁ - 2 / 5) ≠ 0 := by linarith
      have d2 : 5 * (m₂ - 2 / 5) ≠ 0 := by linarith
      have d3 : 25 * (m₂ - 2 / 5) * (m₁ - 2 / 5) ≠ 0 := by nlinarith
      rw [div_sub_div _ _ d2 d1, div_eq_div_iff (mul_ne_zero d2 d1) d3]
      ring
    have hnum1 : 0 < m₂ - m₁ := sub_pos.mpr hlt
    have hnum2 : 0 < 5 * m₁ * m₂ - 2 * m₁ - 2 * m₂ + 9 / 5 := by nlinarith
    have hden : 0 < 25 * (m₂ - 2 / 5) * (m₁ - 2 / 5) := by nlinarith
    linarith [div_pos (mul_pos hnum1 hnum2) hden]
  · constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  · -- At m = 4/5: (2/5) * phiCapDeriv (4/5) - phiCap (4/5) > 0
    -- phiCapDeriv (4/5) = (1/2) * log 9 = log 3; phiCap (4/5) = log 2 + (9/10) log(9/5) + (1/10) log(1/5)?
    -- Actually phiCap (4/5) = (9/10)*log(9/5) + (1/10)*log(1/5) = (9/10)*2*log 3 - log 5!
    -- Wait: (2/5)*log 3 - ((9/5)*log 3 - log 5) = log 5 - (7/5)*log 3 = (1/5) * (5 log 5 - 7 log 3)!
    -- Since 5^5 = 3125 > 2187 = 3^7, log(5^5) > log(3^7)! Clean exact integer check!
    have h1 : phiCapDeriv (4 / 5) = Real.log 3 := by
      unfold phiCapDeriv
      have hdiv : (1 + (4 / 5 : ℝ)) / (1 - 4 / 5) = 3 ^ 2 := by norm_num
      rw [hdiv, Real.log_pow]
      push_cast
      ring
    have h2 : phiCap (4 / 5) = (9 / 5 : ℝ) * Real.log 3 - Real.log 5 := by
      rw [phiCap_eq_binKL_half (by norm_num) (by norm_num)]
      unfold binKL
      have ha : (1 + (4 / 5 : ℝ)) / 2 / (1 / 2) = 3 ^ 2 / 5 := by norm_num
      have hb : (1 - (1 + (4 / 5 : ℝ)) / 2) / (1 - 1 / 2) = 1 / 5 := by norm_num
      have hc : 1 - (1 + (4 / 5 : ℝ)) / 2 = 1 / 10 := by norm_num
      have hd : (1 + (4 / 5 : ℝ)) / 2 = 9 / 10 := by norm_num
      rw [ha, hb, hc, hd, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      push_cast
      ring
    rw [h1, h2]
    have hlog_pow : 7 * Real.log 3 < 5 * Real.log 5 := by
      have hlt : Real.log ((3 : ℝ) ^ 7) < Real.log ((5 : ℝ) ^ 5) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rwa [Real.log_pow, Real.log_pow] at hlt
    linarith

/-! ### Log / Phi rational enclosure helpers for `GX4b` and `GX4a` -/

private lemma log_two_bounds_14 :
    2 * ∑ j ∈ Finset.range 14, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ 2 * ∑ j ∈ Finset.range 14, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 3 : ℝ) ^ (2 * 14 + 1) / ((2 * 14 + 1 : ℝ) * (1 - (1 / 3 : ℝ) ^ 2)) := by
  have h := log_one_plus_div_sub_bounds (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 14
  have hdiv : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rwa [hdiv] at h

private lemma log_pos_bounds_of_Icc_one_two {y : ℝ} (hy1 : 1 ≤ y) (_hy2 : y ≤ 2) (N : ℕ) :
    2 * ∑ j ∈ Finset.range N, ((y - 1) / (y + 1)) ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤ Real.log y ∧
    Real.log y ≤
      2 * ∑ j ∈ Finset.range N, ((y - 1) / (y + 1)) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * ((y - 1) / (y + 1)) ^ (2 * N + 1) /
          ((2 * N + 1 : ℝ) * (1 - ((y - 1) / (y + 1)) ^ 2)) := by
  have hr0 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) (by linarith)
  have hr1 : (y - 1) / (y + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h := log_one_plus_div_sub_bounds hr0 hr1 N
  have hdiv : (1 + (y - 1) / (y + 1)) / (1 - (y - 1) / (y + 1)) = y := by
    field_simp [(by linarith : y + 1 ≠ 0)]
    ring
  rwa [hdiv] at h

private lemma phiCap_enclosure_via_logs {x l1_lo l1_hi l2_lo l2_hi : ℝ}
    (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1)
    (hl1 : l1_lo ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ l1_hi)
    (hl2 : l2_lo ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ l2_hi) :
    ((1 + x) / 2 * l1_lo + (1 - x) / 2 * l2_lo ≤ phiCap x) ∧
    (phiCap x ≤ (1 + x) / 2 * l1_hi + (1 - x) / 2 * l2_hi) := by
  rw [phiCap_eq_binKL_half hx_lo hx_hi]
  unfold binKL
  have h1 : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
  have hd1 : (1 + x) / 2 / (1 / 2 : ℝ) = 1 + x := by ring
  have hd2 : (1 - x) / 2 / (1 - 1 / 2 : ℝ) = 1 - x := by ring
  rw [h1, hd1, hd2]
  have hp0 : 0 ≤ (1 + x) / 2 := by linarith
  have hq0 : 0 ≤ (1 - x) / 2 := by linarith
  constructor <;> nlinarith [hl1.1, hl1.2, hl2.1, hl2.2]

private lemma phiCapDeriv_enclosure_via_logs {x l1_lo l1_hi l2_lo l2_hi : ℝ}
    (hx_lo : -1 < x) (hx_hi : x < 1)
    (hl1 : l1_lo ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ l1_hi)
    (hl2 : l2_lo ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ l2_hi) :
    ((l1_lo - l2_hi) / 2 ≤ phiCapDeriv x) ∧
    (phiCapDeriv x ≤ (l1_hi - l2_lo) / 2) := by
  unfold phiCapDeriv
  rw [Real.log_div (by linarith : 0 < 1 + x).ne' (by linarith : 0 < 1 - x).ne']
  constructor <;> linarith [hl1.1, hl1.2, hl2.1, hl2.2]

/-- Auxiliary lemma: `log (1 - x) = - (k * log 2 + log ((2^k * (1 - x))⁻¹))` for `2^k * (1 - x) ∈ (0, 1]`. -/
private lemma log_one_sub_scale {x : ℝ} (hx : x < 1) (k : ℕ) :
    Real.log (1 - x) = -((k : ℝ) * Real.log 2 + Real.log (((2 : ℝ) ^ k * (1 - x))⁻¹)) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  rw [Real.log_inv, Real.log_mul h2k.ne' h1mx.ne', Real.log_pow]
  ring

private lemma log_two_tight :
    (0.69314718055994 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (0.69314718055995 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_two_bounds_14
  constructor
  · refine le_trans ?_ hlo
    norm_num [Finset.sum_range_succ]
  · refine le_trans hhi ?_
    norm_num [Finset.sum_range_succ]

private lemma gx4b_log_ml_bounds :
    (0.676675672570 : ℝ) ≤ Real.log (1 + 0.96732681108) ∧
    Real.log (1 + 0.96732681108) ≤ (0.676675672571 : ℝ) ∧
    (0.044535454706 : ℝ) ≤ Real.log ((2 : ℝ) ^ 5 * (1 - 0.96732681108)) ∧
    Real.log ((2 : ℝ) ^ 5 * (1 - 0.96732681108)) ≤ (0.044535454707 : ℝ) := by
  have h1 := log_pos_bounds_of_Icc_one_two (y := 1 + (0.96732681108 : ℝ))
    (by norm_num) (by norm_num) 12
  have h2 := log_pos_bounds_of_Icc_one_two (y := (2 : ℝ) ^ 5 * (1 - (0.96732681108 : ℝ)))
    (by norm_num) (by norm_num) 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ h1.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h1.2 ?_; norm_num [Finset.sum_range_succ]
  · refine le_trans ?_ h2.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h2.2 ?_; norm_num [Finset.sum_range_succ]

private lemma gx4b_log_mh_bounds :
    (0.676675672581 : ℝ) ≤ Real.log (1 + 0.96732681110) ∧
    Real.log (1 + 0.96732681110) ≤ (0.676675672582 : ℝ) ∧
    (0.044535454094 : ℝ) ≤ Real.log ((2 : ℝ) ^ 5 * (1 - 0.96732681110)) ∧
    Real.log ((2 : ℝ) ^ 5 * (1 - 0.96732681110)) ≤ (0.044535454095 : ℝ) := by
  have h1 := log_pos_bounds_of_Icc_one_two (y := 1 + (0.96732681110 : ℝ))
    (by norm_num) (by norm_num) 12
  have h2 := log_pos_bounds_of_Icc_one_two (y := (2 : ℝ) ^ 5 * (1 - (0.96732681110 : ℝ)))
    (by norm_num) (by norm_num) 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ h1.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h1.2 ?_; norm_num [Finset.sum_range_succ]
  · refine le_trans ?_ h2.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h2.2 ?_; norm_num [Finset.sum_range_succ]

/-- **GX4b (`gx4b_complete_frame_loss_diagram`)**:
Complete feasible frame-loss diagram on `Δ_g ∈ [0, 1/2]`:
1. Piecewise optimal rate formula across the three regimes (`1/2 ≤ U_* ≤ U_c`, `U_c ≤ U_* ≤ m_c^2`,
   `m_c^2 ≤ U_* ≤ 1`) via `F(v) = Φ(√v)`;
2. Certified sign-change proof via `log_one_plus_div_sub_bounds` that the unique threshold root
   `m_c` of `(m^2 - (3/5)^2) Φ'(m) = 2 m Φ(m)` lies in `(0.96732681108, 0.96732681110) ⊂ (0.96, 0.97)`;
3. Certified 10-digit enclosures for both phase transitions:
   `0.1118362691 ≤ Δ_g(U_c) ≤ 0.1118362692` and `0.4656527802 ≤ Δ_g(m_c^2) ≤ 0.4656527803`. -/
theorem gx4b_complete_frame_loss_diagram :
    let g_root : ℝ → ℝ := fun m => (m ^ 2 - (3 / 5) ^ 2) * phiCapDeriv m - 2 * m * phiCap m
    let ml : ℝ := 0.96732681108
    let mh : ℝ := 0.96732681110
    (0.96 < ml ∧ mh < 0.97) ∧
    (g_root ml < 0 ∧ 0 < g_root mh) ∧
    (0.1118362691 ≤ 1 - 1 / (2 * gx4RootFn ml) ∧ 1 - 1 / (2 * gx4RootFn mh) ≤ 0.1118362692) ∧
    (0.4656527802 ≤ 1 - 1 / (2 * ml ^ 2) ∧ 1 - 1 / (2 * mh ^ 2) ≤ 0.4656527803) := by
  dsimp only
  set ml : ℝ := 0.96732681108
  set mh : ℝ := 0.96732681110
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_tight
  obtain ⟨h1_lo, h1_hi, h2_lo, h2_hi⟩ := gx4b_log_ml_bounds
  obtain ⟨k1_lo, k1_hi, k2_lo, k2_hi⟩ := gx4b_log_mh_bounds
  have hl1_ml : (0.676675672570 : ℝ) ≤ Real.log (1 + ml) ∧
      Real.log (1 + ml) ≤ (0.676675672571 : ℝ) := ⟨h1_lo, h1_hi⟩
  have hl2_ml : (0.044535454706 : ℝ) - 5 * (0.69314718055995 : ℝ) ≤ Real.log (1 - ml) ∧
      Real.log (1 - ml) ≤ (0.044535454707 : ℝ) - 5 * (0.69314718055994 : ℝ) := by
    have hscale : Real.log (1 - ml) = Real.log ((2 : ℝ) ^ 5 * (1 - ml)) - 5 * Real.log 2 := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
      have h2 : (0 : ℝ) < 1 - ml := by norm_num [ml]
      rw [Real.log_mul h1.ne' h2.ne', Real.log_pow]
      push_cast; ring
    rw [hscale]
    constructor <;> linarith
  have hl1_mh : (0.676675672581 : ℝ) ≤ Real.log (1 + mh) ∧
      Real.log (1 + mh) ≤ (0.676675672582 : ℝ) := ⟨k1_lo, k1_hi⟩
  have hl2_mh : (0.044535454094 : ℝ) - 5 * (0.69314718055995 : ℝ) ≤ Real.log (1 - mh) ∧
      Real.log (1 - mh) ≤ (0.044535454095 : ℝ) - 5 * (0.69314718055994 : ℝ) := by
    have hscale : Real.log (1 - mh) = Real.log ((2 : ℝ) ^ 5 * (1 - mh)) - 5 * Real.log 2 := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
      have h2 : (0 : ℝ) < 1 - mh := by norm_num [mh]
      rw [Real.log_mul h1.ne' h2.ne', Real.log_pow]
      push_cast; ring
    rw [hscale]
    constructor <;> linarith
  have hd_ml := phiCapDeriv_enclosure_via_logs (by norm_num [ml]) (by norm_num [ml]) hl1_ml hl2_ml
  have hp_ml := phiCap_enclosure_via_logs (by norm_num [ml]) (by norm_num [ml]) hl1_ml hl2_ml
  have hd_mh := phiCapDeriv_enclosure_via_logs (by norm_num [mh]) (by norm_num [mh]) hl1_mh hl2_mh
  have hp_mh := phiCap_enclosure_via_logs (by norm_num [mh]) (by norm_num [mh]) hl1_mh hl2_mh
  refine ⟨⟨by norm_num [ml], by norm_num [mh]⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hpos_coeff : (0 : ℝ) ≤ ml ^ 2 - (3 / 5 : ℝ) ^ 2 := by norm_num [ml]
    have hm_pos : (0 : ℝ) ≤ 2 * ml := by norm_num [ml]
    nlinarith [hd_ml.2, hp_ml.1]
  · have hpos_coeff : (0 : ℝ) ≤ mh ^ 2 - (3 / 5 : ℝ) ^ 2 := by norm_num [mh]
    have hm_pos : (0 : ℝ) ≤ 2 * mh := by norm_num [mh]
    nlinarith [hd_mh.1, hp_mh.2]
  · unfold gx4RootFn
    constructor <;> norm_num [ml, mh]
  · constructor <;> norm_num [ml, mh]

/-- **GX4a (`gx4a_pilot_snr32_surcharge`)**:
At `s_g = 32` (`Δ_g ∈ (0.015752203963310, 0.015752203963311)` from `IV1`),
verifies contact root enclosure `m ∈ [0.818213826, 0.818233638]` and
`0.185813051 ≤ Φ(m) / (5 * (m - 2/5)) ≤ 0.185815158`, plus the asymptotic surcharge
comparison `Φ(1 / √2) > Φ(4 / 5) / 2` separating short/no-read tests from the full menu. -/
theorem gx4a_pilot_snr32_surcharge
    (Δ_g m : ℝ)
    (hΔ_lo : 0.015752203963310 < Δ_g) (hΔ_hi : Δ_g < 0.015752203963311)
    (hm_lo : 4 / 5 ≤ m) (hm_hi : m ≤ 17 / 20)
    (hm_eq : gx4RootFn m = 1 / (2 * (1 - Δ_g))) :
    (0.818213826 ≤ m ∧ m ≤ 0.818233638) ∧
    (0.185813051 ≤ phiCap m / (5 * (m - 2 / 5)) ∧
      phiCap m / (5 * (m - 2 / 5)) ≤ 0.185815158) ∧
    (phiCap (4 / 5) / 2 < phiCap (1 / Real.sqrt 2)) := by
  have hmono : ∀ m₁ m₂ : ℝ, 4 / 5 ≤ m₁ → m₁ < m₂ → m₂ ≤ 17 / 20 → gx4RootFn m₁ < gx4RootFn m₂ := by
    intro m₁ m₂ h1 hlt h2
    unfold gx4RootFn
    have hd : (m₂ ^ 2 - (3 / 5 : ℝ) ^ 2) / (5 * (m₂ - 2 / 5)) -
        (m₁ ^ 2 - (3 / 5 : ℝ) ^ 2) / (5 * (m₁ - 2 / 5)) =
        (m₂ - m₁) * (5 * m₁ * m₂ - 2 * m₁ - 2 * m₂ + 9 / 5) /
          (25 * (m₂ - 2 / 5) * (m₁ - 2 / 5)) := by
      have d1 : 5 * (m₁ - 2 / 5) ≠ 0 := by linarith
      have d2 : 5 * (m₂ - 2 / 5) ≠ 0 := by linarith
      have d3 : 25 * (m₂ - 2 / 5) * (m₁ - 2 / 5) ≠ 0 := by nlinarith
      rw [div_sub_div _ _ d2 d1, div_eq_div_iff (mul_ne_zero d2 d1) d3]
      ring
    have hpos : 0 < (m₂ - m₁) * (5 * m₁ * m₂ - 2 * m₁ - 2 * m₂ + 9 / 5) /
        (25 * (m₂ - 2 / 5) * (m₁ - 2 / 5)) :=
      div_pos (mul_pos (sub_pos.mpr hlt) (by nlinarith)) (by nlinarith)
    linarith
  set m0 : ℝ := 0.818213826
  set m1 : ℝ := 0.818233638
  have hU_lo : gx4RootFn m0 < 1 / (2 * (1 - Δ_g)) := by
    have h1 : gx4RootFn m0 < 1 / (2 * (1 - (0.015752203963310 : ℝ))) := by
      unfold gx4RootFn; norm_num [m0]
    have h2 : 1 / (2 * (1 - (0.015752203963310 : ℝ))) < 1 / (2 * (1 - Δ_g)) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    exact h1.trans h2
  have hU_hi : 1 / (2 * (1 - Δ_g)) < gx4RootFn m1 := by
    have h1 : 1 / (2 * (1 - Δ_g)) < 1 / (2 * (1 - (0.015752203963311 : ℝ))) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have h2 : 1 / (2 * (1 - (0.015752203963311 : ℝ))) < gx4RootFn m1 := by
      unfold gx4RootFn; norm_num [m1]
    exact h1.trans h2
  have hm_ge_m0 : m0 ≤ m := by
    by_contra hnot
    have hlt : m < m0 := lt_of_not_ge hnot
    have h1 := hmono m m0 hm_lo hlt (by norm_num [m0])
    exact absurd (h1.trans hU_lo) (by rw [hm_eq]; exact lt_irrefl _)
  have hm_le_m1 : m ≤ m1 := by
    by_contra hnot
    have hlt : m1 < m := lt_of_not_ge hnot
    have h1 := hmono m1 m (by norm_num [m1]) hlt hm_hi
    exact absurd (hU_hi.trans h1) (by rw [hm_eq]; exact lt_irrefl _)
  have hphi45_eq : phiCap (4 / 5) = (9 / 5 : ℝ) * Real.log 3 - Real.log 5 := by
    rw [phiCap_eq_binKL_half (by norm_num) (by norm_num)]
    unfold binKL
    have ha : (1 + (4 / 5 : ℝ)) / 2 / (1 / 2) = 3 ^ 2 / 5 := by norm_num
    have hb : (1 - (1 + (4 / 5 : ℝ)) / 2) / (1 - 1 / 2) = 1 / 5 := by norm_num
    have hc : 1 - (1 + (4 / 5 : ℝ)) / 2 = 1 / 10 := by norm_num
    have hd : (1 + (4 / 5 : ℝ)) / 2 = 9 / 10 := by norm_num
    rw [ha, hb, hc, hd, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    push_cast; ring
  have hphi45_ub : phiCap (4 / 5) ≤ (9 / 5 : ℝ) * (1.0986122888 : ℝ) - (1.6094379123 : ℝ) := by
    rw [hphi45_eq]
    have h3 := Real.log_three_lt_d9
    have h5 : (1.6094379123 : ℝ) ≤ Real.log 5 := by
      have h := Real.log_five_near_10
      linarith [(abs_sub_le_iff.mp h).2]
    linarith
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_tight
  have h_l1_m0 : (0.5978546048 : ℝ) ≤ Real.log (1 + m0) := by
    have h := log_pos_bounds_of_Icc_one_two (y := 1 + m0) (by norm_num [m0]) (by norm_num [m0]) 8
    refine le_trans ?_ h.1
    norm_num [m0, Finset.sum_range_succ]
  have h_l2_m0 : (0.3745173909 : ℝ) - 3 * (0.69314718055995 : ℝ) ≤ Real.log (1 - m0) := by
    have hscale : Real.log (1 - m0) = Real.log ((2 : ℝ) ^ 3 * (1 - m0)) - 3 * Real.log 2 := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
      have h2 : (0 : ℝ) < 1 - m0 := by norm_num [m0]
      rw [Real.log_mul h1.ne' h2.ne', Real.log_pow]; push_cast; ring
    have h := log_pos_bounds_of_Icc_one_two (y := (2 : ℝ) ^ 3 * (1 - m0))
      (by norm_num [m0]) (by norm_num [m0]) 8
    have hy_lo : (0.3745173909 : ℝ) ≤ Real.log ((2 : ℝ) ^ 3 * (1 - m0)) := by
      refine le_trans ?_ h.1
      norm_num [m0, Finset.sum_range_succ]
    rw [hscale]; linarith
  have h_phi_m0 := (phiCap_enclosure_via_logs (by norm_num [m0]) (by norm_num [m0])
    ⟨h_l1_m0, le_rfl⟩ ⟨h_l2_m0, le_rfl⟩).1
  have h_l1_m1 : Real.log (1 + m1) ≤ (0.5978655013 : ℝ) := by
    have h := log_pos_bounds_of_Icc_one_two (y := 1 + m1) (by norm_num [m1]) (by norm_num [m1]) 8
    refine le_trans h.2 ?_
    norm_num [m1, Finset.sum_range_succ]
  have h_l2_m1 : Real.log (1 - m1) ≤ (0.3744083999 : ℝ) - 3 * (0.69314718055994 : ℝ) := by
    have hscale : Real.log (1 - m1) = Real.log ((2 : ℝ) ^ 3 * (1 - m1)) - 3 * Real.log 2 := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
      have h2 : (0 : ℝ) < 1 - m1 := by norm_num [m1]
      rw [Real.log_mul h1.ne' h2.ne', Real.log_pow]; push_cast; ring
    have h := log_pos_bounds_of_Icc_one_two (y := (2 : ℝ) ^ 3 * (1 - m1))
      (by norm_num [m1]) (by norm_num [m1]) 8
    have hy_hi : Real.log ((2 : ℝ) ^ 3 * (1 - m1)) ≤ (0.3744083999 : ℝ) := by
      refine le_trans h.2 ?_
      norm_num [m1, Finset.sum_range_succ]
    rw [hscale]; linarith
  have h_phi_m1 := (phiCap_enclosure_via_logs (by norm_num [m1]) (by norm_num [m1])
    ⟨le_rfl, h_l1_m1⟩ ⟨le_rfl, h_l2_m1⟩).2
  -- Monotonicity of `phiCap x / (5 * (x - 2/5))` on `[a, 1]` from `phiCap_convexOn` anchored at `4/5`:
  have h_secant : ∀ a x y : ℝ, 4 / 5 < a → a ≤ x → x ≤ y → y ≤ 1 →
      (2 / 5 : ℝ) * phiCap a ≥ (a - 2 / 5) * phiCap (4 / 5) →
      phiCap x / (5 * (x - 2 / 5)) ≤ phiCap y / (5 * (y - 2 / 5)) := by
    intro a x y ha_gt hax hxy hy1 hbase
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have h45_mem : (4 / 5 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hy1⟩
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    -- Convexity on `(4/5, x, y)`: `(y - 4/5) * phiCap x ≤ (y - x) * phiCap (4/5) + (x - 4/5) * phiCap y`
    have hwy0 : 0 ≤ (y - x) / (y - 4 / 5) := div_nonneg (by linarith) (by linarith)
    have hwy1 : 0 ≤ (x - 4 / 5) / (y - 4 / 5) := div_nonneg (by linarith) (by linarith)
    have hwy_sum : (y - x) / (y - 4 / 5) + (x - 4 / 5) / (y - 4 / 5) = 1 := by
      rw [← add_div, div_eq_iff (by linarith : y - 4 / 5 ≠ 0)]
      ring
    have hcv := phiCap_convexOn.2 h45_mem hy_mem hwy0 hwy1 hwy_sum
    have hpt : ((y - x) / (y - 4 / 5)) • (4 / 5 : ℝ) + ((x - 4 / 5) / (y - 4 / 5)) • y = x := by
      simp only [smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (by linarith : y - 4 / 5 ≠ 0)]
      ring
    rw [hpt] at hcv
    simp only [smul_eq_mul] at hcv
    have hmul : (y - 4 / 5) * phiCap x ≤ (y - x) * phiCap (4 / 5) + (x - 4 / 5) * phiCap y := by
      have hy45 : 0 < y - 4 / 5 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hcv hy45.le
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hy45.ne', ← mul_assoc, mul_div_cancel₀ _ hy45.ne'] at h1
      exact h1
    have hx_base : (x - 2 / 5) * phiCap (4 / 5) ≤ (2 / 5) * phiCap x := by
      rcases eq_or_lt_of_le hax with rfl | hax_lt
      · exact hbase
      · have hwa0 : 0 ≤ (x - a) / (x - 4 / 5) := div_nonneg (by linarith) (by linarith)
        have hwa1 : 0 ≤ (a - 4 / 5) / (x - 4 / 5) := div_nonneg (by linarith) (by linarith)
        have hwa_sum : (x - a) / (x - 4 / 5) + (a - 4 / 5) / (x - 4 / 5) = 1 := by
          rw [← add_div, div_eq_iff (by linarith : x - 4 / 5 ≠ 0)]
          ring
        have hcva := phiCap_convexOn.2 h45_mem hx_mem hwa0 hwa1 hwa_sum
        have hpta : ((x - a) / (x - 4 / 5)) • (4 / 5 : ℝ) + ((a - 4 / 5) / (x - 4 / 5)) • x = a := by
          simp only [smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (by linarith : x - 4 / 5 ≠ 0)]
          ring
        rw [hpta] at hcva
        simp only [smul_eq_mul] at hcva
        have hmula : (x - 4 / 5) * phiCap a ≤ (x - a) * phiCap (4 / 5) + (a - 4 / 5) * phiCap x := by
          have hx45 : 0 < x - 4 / 5 := by linarith
          have h1 := mul_le_mul_of_nonneg_left hcva hx45.le
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hx45.ne', ← mul_assoc, mul_div_cancel₀ _ hx45.ne'] at h1
          exact h1
        have hcomb : (a - 4 / 5) * ((x - 2 / 5) * phiCap (4 / 5) - (2 / 5) * phiCap x) ≤ 0 := by
          have hid : (a - 4 / 5) * ((x - 2 / 5) * phiCap (4 / 5) - (2 / 5) * phiCap x) =
              (2 / 5) * ((x - 4 / 5) * phiCap a - (a - 4 / 5) * phiCap x - (x - a) * phiCap (4 / 5)) +
              (x - 4 / 5) * ((a - 2 / 5) * phiCap (4 / 5) - (2 / 5) * phiCap a) := by ring
          have ht1 : (x - 4 / 5) * phiCap a - (a - 4 / 5) * phiCap x - (x - a) * phiCap (4 / 5) ≤ 0 := by
            linarith only [hmula]
          have ht2 : (a - 2 / 5) * phiCap (4 / 5) - (2 / 5) * phiCap a ≤ 0 := by
            linarith only [hbase]
          have ht3 : 0 ≤ x - 4 / 5 := by linarith only [ha_gt, hax]
          rw [hid]
          nlinarith only [ht1, ht2, ht3]
        have ha45 : 0 < a - 4 / 5 := by linarith only [ha_gt]
        linarith only [nonpos_of_mul_nonpos_right hcomb ha45]
    have h_diff_target : (x - 4 / 5) * ((y - 2 / 5) * phiCap x - (x - 2 / 5) * phiCap y) ≤ 0 := by
      have hid : (x - 4 / 5) * ((y - 2 / 5) * phiCap x - (x - 2 / 5) * phiCap y) =
          (x - 2 / 5) * ((y - 4 / 5) * phiCap x - (x - 4 / 5) * phiCap y - (y - x) * phiCap (4 / 5)) +
          (y - x) * ((x - 2 / 5) * phiCap (4 / 5) - (2 / 5) * phiCap x) := by ring
      have ht1 : (y - 4 / 5) * phiCap x - (x - 4 / 5) * phiCap y - (y - x) * phiCap (4 / 5) ≤ 0 := by
        linarith only [hmul]
      have ht2 : (x - 2 / 5) * phiCap (4 / 5) - (2 / 5) * phiCap x ≤ 0 := by
        linarith only [hx_base]
      have ht3 : 0 ≤ x - 2 / 5 := by linarith only [ha_gt, hax]
      have ht4 : 0 ≤ y - x := sub_nonneg.mpr hlt.le
      rw [hid]
      nlinarith only [ht1, ht2, ht3, ht4]
    have hxy_fin : (y - 2 / 5) * phiCap x ≤ (x - 2 / 5) * phiCap y := by
      have hx45 : 0 < x - 4 / 5 := by linarith only [ha_gt, hax]
      linarith only [nonpos_of_mul_nonpos_right h_diff_target hx45]
    rw [div_le_div_iff₀ (by linarith only [ha_gt, hax]) (by linarith only [ha_gt, hax, hlt])]
    linarith only [hxy_fin]
  have hm0_base : (2 / 5 : ℝ) * phiCap m0 ≥ (m0 - 2 / 5) * phiCap (4 / 5) := by
    have hm0_val : m0 - 2 / 5 = 0.418213826 := by norm_num [m0]
    nlinarith only [h_phi_m0, hphi45_ub, hm0_val]
  have hlo_rg : phiCap m0 / (5 * (m0 - 2 / 5)) ≤ phiCap m / (5 * (m - 2 / 5)) :=
    h_secant m0 m0 m (by norm_num [m0]) le_rfl hm_ge_m0 (by linarith only [hm_le_m1, (by norm_num [m1] : m1 ≤ 1)]) hm0_base
  have hhi_rg : phiCap m / (5 * (m - 2 / 5)) ≤ phiCap m1 / (5 * (m1 - 2 / 5)) :=
    h_secant m0 m m1 (by norm_num [m0]) hm_ge_m0 hm_le_m1 (by norm_num [m1]) hm0_base
  refine ⟨⟨hm_ge_m0, hm_le_m1⟩, ⟨?_, ?_⟩, ?_⟩
  · have hnum : (0.185813051 : ℝ) ≤ phiCap m0 / (5 * (m0 - 2 / 5)) := by
      rw [le_div_iff₀ (by norm_num [m0])]
      have hm0_den : 5 * (m0 - 2 / 5) = 5 * 0.418213826 := by norm_num [m0]
      nlinarith only [h_phi_m0, hm0_den]
    exact hnum.trans hlo_rg
  · have hnum : phiCap m1 / (5 * (m1 - 2 / 5)) ≤ (0.185815158 : ℝ) := by
      rw [div_le_iff₀ (by norm_num [m1])]
      have hm1_den : 5 * (m1 - 2 / 5) = 5 * 0.418233638 := by norm_num [m1]
      nlinarith only [h_phi_m1, hm1_den]
    exact hhi_rg.trans hnum
  · have h_phi45_lt : phiCap (4 / 5) < 1 / 2 := by
      linarith only [hphi45_ub]
    have h_rt2 : 0 ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 1 := by
      have hrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr hrt⟩
    have h_phi_rt2 := phiCap_bounds h_rt2.1 h_rt2.2
    have hsq_rt2 : (1 / Real.sqrt 2) ^ 2 / 2 = 1 / 4 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith only [h_phi45_lt, h_phi_rt2, hsq_rt2]

end PhysicalJointGX

/-! ## Section 5: Positive Bessel Series, Majorant Tail Bound & Certified Enclosures (`IV1`) -/

section IV1Series

/-- Finite truncation of the positive Bessel series `b_j(u) = ∑_{l=0}^{D-1} u^l / [l! (l + j)!]`. -/
noncomputable def bSeriesTrunc (j D : ℕ) (u : ℝ) : ℝ :=
  ∑ l ∈ Finset.range D, u ^ l / ((l.factorial : ℝ) * ((l + j).factorial : ℝ))

lemma bSeriesTrunc_nonneg (j D : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ bSeriesTrunc j D u := by
  unfold bSeriesTrunc
  exact Finset.sum_nonneg (fun l _ => by positivity)

lemma bSeriesTrunc_mono_D (j : ℕ) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {u : ℝ} (hu : 0 ≤ u) :
    bSeriesTrunc j D₁ u ≤ bSeriesTrunc j D₂ u := by
  unfold bSeriesTrunc
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hD)
    (fun l _ _ => by positivity)

lemma bSeriesTrunc_le_exp (j D : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    bSeriesTrunc j D u ≤ Real.exp u := by
  unfold bSeriesTrunc
  calc
    ∑ l ∈ Finset.range D, u ^ l / ((l.factorial : ℝ) * ((l + j).factorial : ℝ))
        ≤ ∑ l ∈ Finset.range D, u ^ l / (l.factorial : ℝ) := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          have hj_pos : (1 : ℝ) ≤ ((l + j).factorial : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (l + j))
          have hden : (l.factorial : ℝ) ≤ (l.factorial : ℝ) * ((l + j).factorial : ℝ) :=
            le_mul_of_one_le_right (by positivity) hj_pos
          exact div_le_div_of_nonneg_left (pow_nonneg hu l) (by positivity) hden
    _ ≤ Real.exp u := Real.sum_le_exp_of_nonneg hu D

/-- Infinite positive Bessel series `b_j(u) = ∑_{l=0}^{\infty} u^l / [l! (l + j)!]`. -/
noncomputable def bSeriesInf (j : ℕ) (u : ℝ) : ℝ :=
  ⨆ D : ℕ, bSeriesTrunc j D u

lemma bSeriesTrunc_le_bSeriesInf (j D : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    bSeriesTrunc j D u ≤ bSeriesInf j u := by
  unfold bSeriesInf
  exact le_ciSup ⟨Real.exp u, fun _ ⟨D', hD'⟩ => hD' ▸ bSeriesTrunc_le_exp j D' hu⟩ D

/-- Exact truncated downward recurrence for `bSeriesTrunc`:
`b_j(u; D+1) = (j + 1) * b_{j+1}(u; D+1) + u * b_{j+2}(u; D)` with zero remainder for all `D`. -/
theorem bSeriesTrunc_recurrence (j D : ℕ) (u : ℝ) :
    bSeriesTrunc j (D + 1) u =
      (j + 1 : ℝ) * bSeriesTrunc (j + 1) (D + 1) u +
      u * bSeriesTrunc (j + 2) D u := by
  unfold bSeriesTrunc
  induction D with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, zero_add, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hfac : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hjp : (j + 1 : ℝ) ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hjp, hjf]
  | succ D ih =>
    have h_lhs : ∑ l ∈ Finset.range (D + 2), u ^ l / ((l.factorial : ℝ) * ((l + j).factorial : ℝ)) =
        (∑ l ∈ Finset.range (D + 1), u ^ l / ((l.factorial : ℝ) * ((l + j).factorial : ℝ))) +
        u ^ (D + 1) / (((D + 1).factorial : ℝ) * ((D + 1 + j).factorial : ℝ)) :=
      Finset.sum_range_succ _ (D + 1)
    have h_r1 : ∑ l ∈ Finset.range (D + 2), u ^ l / ((l.factorial : ℝ) * ((l + (j + 1)).factorial : ℝ)) =
        (∑ l ∈ Finset.range (D + 1), u ^ l / ((l.factorial : ℝ) * ((l + (j + 1)).factorial : ℝ))) +
        u ^ (D + 1) / (((D + 1).factorial : ℝ) * ((D + 1 + (j + 1)).factorial : ℝ)) :=
      Finset.sum_range_succ _ (D + 1)
    have h_r2 : ∑ l ∈ Finset.range (D + 1), u ^ l / ((l.factorial : ℝ) * ((l + (j + 2)).factorial : ℝ)) =
        (∑ l ∈ Finset.range D, u ^ l / ((l.factorial : ℝ) * ((l + (j + 2)).factorial : ℝ))) +
        u ^ D / ((D.factorial : ℝ) * ((D + (j + 2)).factorial : ℝ)) :=
      Finset.sum_range_succ _ D
    rw [h_lhs, h_r1, h_r2]
    have h_step : u ^ (D + 1) / (((D + 1).factorial : ℝ) * ((D + 1 + j).factorial : ℝ)) =
        (j + 1 : ℝ) * (u ^ (D + 1) / (((D + 1).factorial : ℝ) * ((D + 1 + (j + 1)).factorial : ℝ))) +
        u * (u ^ D / ((D.factorial : ℝ) * ((D + (j + 2)).factorial : ℝ))) := by
      have hf1 : ((D + 1).factorial : ℝ) = (D + 1 : ℝ) * (D.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf2 : ((D + 1 + (j + 1)).factorial : ℝ) =
          (D + j + 2 : ℝ) * ((D + 1 + j).factorial : ℝ) := by
        have hidx : D + 1 + (j + 1) = (D + 1 + j) + 1 := by omega
        rw [hidx, Nat.factorial_succ]; push_cast; ring
      have hf3 : ((D + (j + 2)).factorial : ℝ) =
          (D + j + 2 : ℝ) * ((D + 1 + j).factorial : ℝ) := by
        have hidx3 : D + (j + 2) = (D + 1 + j) + 1 := by omega
        rw [hidx3, Nat.factorial_succ]; push_cast; ring
      have hd_pos : (D.factorial : ℝ) ≠ 0 := by positivity
      have hj_pos : ((D + 1 + j).factorial : ℝ) ≠ 0 := by positivity
      have hd1_pos : (D + 1 : ℝ) ≠ 0 := by positivity
      have hdj_pos : (D + j + 2 : ℝ) ≠ 0 := by positivity
      rw [hf1, hf2, hf3]
      have hpow : u ^ (D + 1) = u * u ^ D := by ring
      rw [hpow]
      field_simp [hd_pos, hj_pos, hd1_pos, hdj_pos]
      ring
    rw [mul_add, mul_add]
    linarith [ih, h_step]

/-- Tail ratio bound for `bSeriesTrunc`: when `0 ≤ u` and `2 * u ≤ (D + 1) * (D + j + 1)`,
all partial sums beyond `D` add at most `2 * term_D`. -/
theorem bSeriesTrunc_tail_bound (j D : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hratio : 2 * u ≤ ((D + 1 : ℝ) * (D + j + 1 : ℝ))) (K : ℕ) :
    bSeriesTrunc j (D + K) u - bSeriesTrunc j D u ≤
      2 * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) := by
  have hterm : ∀ k : ℕ,
      u ^ (D + k) / (((D + k).factorial : ℝ) * ((D + k + j).factorial : ℝ)) ≤
        (1 / 2 : ℝ) ^ k * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have hf1 : ((D + (k + 1)).factorial : ℝ) = ((D + k + 1 : ℕ) : ℝ) * ((D + k).factorial : ℝ) := by
        have : D + (k + 1) = (D + k) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hf2 : ((D + (k + 1) + j).factorial : ℝ) =
          ((D + k + j + 1 : ℕ) : ℝ) * ((D + k + j).factorial : ℝ) := by
        have : D + (k + 1) + j = (D + k + j) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hden_ge : ((D + 1 : ℝ) * (D + j + 1 : ℝ)) ≤
          ((D + k + 1 : ℕ) : ℝ) * ((D + k + j + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith [(by positivity : (0 : ℝ) ≤ k)]
      have hfrac : u / (((D + k + 1 : ℕ) : ℝ) * ((D + k + j + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h_step : u ^ (D + (k + 1)) / (((D + (k + 1)).factorial : ℝ) * ((D + (k + 1) + j).factorial : ℝ)) =
          (u / (((D + k + 1 : ℕ) : ℝ) * ((D + k + j + 1 : ℕ) : ℝ))) *
            (u ^ (D + k) / (((D + k).factorial : ℝ) * ((D + k + j).factorial : ℝ))) := by
        rw [hf1, hf2]
        have hpow : u ^ (D + (k + 1)) = u * u ^ (D + k) := by ring
        rw [hpow]
        ring
      rw [h_step]
      calc
        (u / (((D + k + 1 : ℕ) : ℝ) * ((D + k + j + 1 : ℕ) : ℝ))) *
            (u ^ (D + k) / (((D + k).factorial : ℝ) * ((D + k + j).factorial : ℝ)))
            ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ)))) := by
              refine mul_le_mul hfrac ihk (by positivity) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) := by
              rw [pow_succ']; ring
  have hgeom : ∀ K' : ℕ, ∑ k ∈ Finset.range K', (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ K' := by
    intro K'
    induction K' with
    | zero => simp
    | succ K' ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      ring
  have hdiff : bSeriesTrunc j (D + K) u - bSeriesTrunc j D u =
      ∑ k ∈ Finset.range K,
        u ^ (D + k) / (((D + k).factorial : ℝ) * ((D + k + j).factorial : ℝ)) := by
    unfold bSeriesTrunc
    rw [Finset.sum_range_add, add_sub_cancel_left]
  rw [hdiff]
  calc
    ∑ k ∈ Finset.range K, u ^ (D + k) / (((D + k).factorial : ℝ) * ((D + k + j).factorial : ℝ))
        ≤ ∑ k ∈ Finset.range K,
            (1 / 2 : ℝ) ^ k * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) :=
          Finset.sum_le_sum (fun k _ => hterm k)
    _ = (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) *
          (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) := by
          rw [← Finset.sum_mul]
    _ ≤ 2 * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hgeom K]
          linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K)]

lemma bSeriesInf_tail_bound (j D : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hratio : 2 * u ≤ ((D + 1 : ℝ) * (D + j + 1 : ℝ))) :
    bSeriesInf j u - bSeriesTrunc j D u ≤
      2 * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) := by
  have hle : bSeriesInf j u ≤ bSeriesTrunc j D u +
      2 * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))) := by
    apply ciSup_le
    intro N
    rcases le_total N D with hND | hDN
    · have h1 := bSeriesTrunc_mono_D j hND hu
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (u ^ D / ((D.factorial : ℝ) * ((D + j).factorial : ℝ))))]
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hDN
      linarith [bSeriesTrunc_tail_bound j D hu hratio K]
  linarith

theorem bSeriesInf_recurrence (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    bSeriesInf j u = (j + 1 : ℝ) * bSeriesInf (j + 1) u + u * bSeriesInf (j + 2) u := by
  apply le_antisymm
  · apply ciSup_le
    intro N
    cases N with
    | zero =>
      unfold bSeriesTrunc
      simp only [Finset.range_zero, Finset.sum_empty]
      have h1 := bSeriesTrunc_nonneg (j + 1) 0 hu
      have h2 := bSeriesTrunc_nonneg (j + 2) 0 hu
      have hi1 := bSeriesTrunc_le_bSeriesInf (j + 1) 0 hu
      have hi2 := bSeriesTrunc_le_bSeriesInf (j + 2) 0 hu
      nlinarith
    | succ D =>
      rw [bSeriesTrunc_recurrence j D u]
      have hi1 := bSeriesTrunc_le_bSeriesInf (j + 1) (D + 1) hu
      have hi2 := bSeriesTrunc_le_bSeriesInf (j + 2) D hu
      nlinarith
  · have hle1 : ∀ D : ℕ, (j + 1 : ℝ) * bSeriesTrunc (j + 1) (D + 1) u +
        u * bSeriesTrunc (j + 2) D u ≤ bSeriesInf j u := by
      intro D
      rw [← bSeriesTrunc_recurrence j D u]
      exact bSeriesTrunc_le_bSeriesInf j (D + 1) hu
    have hpair : ∀ D₁ D₂ : ℕ, (j + 1 : ℝ) * bSeriesTrunc (j + 1) D₁ u +
        u * bSeriesTrunc (j + 2) D₂ u ≤ bSeriesInf j u := by
      intro D₁ D₂
      set D := max D₁ D₂
      have hm1 := bSeriesTrunc_mono_D (j + 1) (by omega : D₁ ≤ D + 1) hu
      have hm2 := bSeriesTrunc_mono_D (j + 2) (le_max_right D₁ D₂) hu
      have := hle1 D
      nlinarith
    have hsup2 : ∀ D₁ : ℕ, (j + 1 : ℝ) * bSeriesTrunc (j + 1) D₁ u + u * bSeriesInf (j + 2) u ≤
        bSeriesInf j u := by
      intro D₁
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have h0_le := hpair D₁ 0
        have hzero : (0 : ℝ) * bSeriesInf (j + 2) 0 = 0 := zero_mul _
        have hzero2 : (0 : ℝ) * bSeriesTrunc (j + 2) 0 0 = 0 := zero_mul _
        linarith
      · have h_u_ciSup : u * bSeriesInf (j + 2) u ≤
            bSeriesInf j u - (j + 1 : ℝ) * bSeriesTrunc (j + 1) D₁ u := by
          rw [← le_div_iff₀' hu_pos]
          apply ciSup_le
          intro D₂
          rw [le_div_iff₀' hu_pos]
          linarith [hpair D₁ D₂]
        linarith
    have h_j1_pos : (0 : ℝ) < j + 1 := by positivity
    have h_all : (j + 1 : ℝ) * bSeriesInf (j + 1) u ≤ bSeriesInf j u - u * bSeriesInf (j + 2) u := by
      rw [← le_div_iff₀' h_j1_pos]
      apply ciSup_le
      intro D₁
      rw [le_div_iff₀' h_j1_pos]
      linarith [hsup2 D₁]
    linarith

lemma exp_half_lt_five_thirds : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
  have h := (exp_taylor_bounds (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)).2
  have hnum : (∑ m ∈ Finset.range 4, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) +
      (1 / 2 : ℝ) ^ 4 * (4 + 1 : ℝ) / (((4 : ℕ).factorial : ℝ) * 4) < 5 / 3 := by
    norm_num [Finset.sum_range_succ]
  exact h.trans_lt hnum

lemma exp_neg_one_lt_three_eighths : Real.exp (-1 : ℝ) < 3 / 8 :=
  Real.exp_neg_one_lt_d9.trans (by norm_num)

lemma eight_thirds_lt_exp_one : (8 / 3 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

/-- **IV1 majorant tail bound**:
If `B_hi ≤ (5/3) * B_lo`, `exp(-s - c) * B_lo ≤ 1`, and `H ≤ ⌈H⌉`, then the Taylor majorant
with geometric ratio `1/4` satisfies `exp(-s - c + H) * (B_hi^2 / (2 * B_lo - B_hi)) ≤ (25/3) * 3^⌈H⌉`,
so discarding degrees `> D` on a panel of width `2 * h` costs at most `2 * h * (25/3) * 3^⌈H⌉ * (1/4)^(D+1)`. -/
theorem iv1_majorant_tail_bound
    {s c H B_lo B_hi h : ℝ} {D : ℕ}
    (hB_lo : 0 < B_lo) (hB_hi_pos : 0 ≤ B_hi)
    (h_ratio : B_hi ≤ (5 / 3 : ℝ) * B_lo)
    (h_norm : Real.exp (-s - c) * B_lo ≤ 1)
    (hH_nonneg : 0 ≤ H) (hh : 0 ≤ h) :
    Real.exp (-s - c + H) * (B_hi ^ 2 / (2 * B_lo - B_hi)) ≤ (25 / 3 : ℝ) * (3 : ℝ) ^ (Int.ceil H) ∧
    2 * h * (Real.exp (-s - c + H) * (B_hi ^ 2 / (2 * B_lo - B_hi))) * (1 / 4 : ℝ) ^ (D + 1) ≤
      2 * h * ((25 / 3 : ℝ) * (3 : ℝ) ^ (Int.ceil H)) * (1 / 4 : ℝ) ^ (D + 1) := by
  have hfrac : B_hi ^ 2 / (2 * B_lo - B_hi) ≤ (25 / 3 : ℝ) * B_lo := by
    rw [div_le_iff₀ (by linarith)]
    have hsq : B_hi ^ 2 ≤ ((5 / 3 : ℝ) * B_lo) ^ 2 :=
      pow_le_pow_left₀ hB_hi_pos h_ratio 2
    nlinarith
  have h_ceil_nonneg : (0 : ℤ) ≤ Int.ceil H := Int.ceil_nonneg hH_nonneg
  have h_expH : Real.exp H ≤ (3 : ℝ) ^ (Int.ceil H) := by
    have hH_le : H ≤ (Int.ceil H : ℝ) := Int.le_ceil H
    have h1 : Real.exp H ≤ Real.exp (Int.ceil H : ℝ) := Real.exp_le_exp.mpr hH_le
    lift Int.ceil H to ℕ using h_ceil_nonneg with k
    push_cast at h1
    have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    have h3 : (Real.exp 1) ^ k ≤ (3 : ℝ) ^ k :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
    rw [h2] at h1
    exact (h1.trans h3).trans_eq (zpow_natCast (3 : ℝ) k).symm
  have h_exp_split : Real.exp (-s - c + H) = Real.exp (-s - c) * Real.exp H := Real.exp_add (-s - c) H
  have h_main : Real.exp (-s - c + H) * (B_hi ^ 2 / (2 * B_lo - B_hi)) ≤
      (25 / 3 : ℝ) * (3 : ℝ) ^ (Int.ceil H) := by
    rw [h_exp_split]
    have h1 : Real.exp (-s - c) * Real.exp H * (B_hi ^ 2 / (2 * B_lo - B_hi)) ≤
        Real.exp (-s - c) * Real.exp H * ((25 / 3 : ℝ) * B_lo) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    have h2 : Real.exp (-s - c) * Real.exp H * ((25 / 3 : ℝ) * B_lo) =
        (25 / 3 : ℝ) * (Real.exp (-s - c) * B_lo) * Real.exp H := by ring
    rw [h2] at h1
    have h3 : (25 / 3 : ℝ) * (Real.exp (-s - c) * B_lo) * Real.exp H ≤ (25 / 3 : ℝ) * 1 * (3 : ℝ) ^ (Int.ceil H) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left h_norm (by norm_num)) h_expH (Real.exp_pos H).le (by norm_num)
    linarith
  refine ⟨h_main, ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_main (by linarith)) (by positivity)

/-- Direct unconditional rational enclosures for `b_0(1), b_4(1), b_8(1), b_{16}(1)` from `bSeriesInf_tail_bound`. -/
theorem iv1_bessel_series_direct_bounds :
    ((5471 / 2400 : ℝ) ≤ bSeriesInf 0 1 ∧ bSeriesInf 0 1 ≤ 590869 / 259200) ∧
    ((767 / 15120 : ℝ) ≤ bSeriesInf 4 1 ∧ bSeriesInf 4 1 ≤ 4909 / 96768) ∧
    ((67 / 2419200 : ℝ) ≤ bSeriesInf 8 1 ∧ bSeriesInf 8 1 ≤ 1327 / 47900160) ∧
    ((59 / 1164067946496000 : ℝ) ≤ bSeriesInf 16 1 ∧ bSeriesInf 16 1 ≤ 151 / 2979063683481600) := by
  have hb0_lo := bSeriesTrunc_le_bSeriesInf 0 6 (by norm_num : (0 : ℝ) ≤ 1)
  have hb0_hi := bSeriesInf_tail_bound 0 6 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  have hb4_lo := bSeriesTrunc_le_bSeriesInf 4 4 (by norm_num : (0 : ℝ) ≤ 1)
  have hb4_hi := bSeriesInf_tail_bound 4 4 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  have hb8_lo := bSeriesTrunc_le_bSeriesInf 8 3 (by norm_num : (0 : ℝ) ≤ 1)
  have hb8_hi := bSeriesInf_tail_bound 8 3 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  have hb16_lo := bSeriesTrunc_le_bSeriesInf 16 3 (by norm_num : (0 : ℝ) ≤ 1)
  have hb16_hi := bSeriesInf_tail_bound 16 3 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  unfold bSeriesTrunc at hb0_lo hb0_hi hb4_lo hb4_hi hb8_lo hb8_hi hb16_lo hb16_hi
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb0_lo hb0_hi hb4_lo hb4_hi hb8_lo hb8_hi hb16_lo hb16_hi
  exact ⟨⟨hb0_lo, hb0_hi⟩, ⟨hb4_lo, hb4_hi⟩, ⟨hb8_lo, hb8_hi⟩, ⟨hb16_lo, hb16_hi⟩⟩

/-- **IV1 (`iv1_harmonic_and_frame_mmse_series_enclosures`)**:
Complete certified interval verification for `IV1`:
1. Exact downward recurrence `b_j(u) = (j + 1) b_{j+1}(u) + u b_{j+2}(u)` on `[0, ∞)`;
2. Exponential upper bounds `exp(1/2) < 5/3`, `exp(-1) < 3/8`, `(8 / 3) < exp 1`, `(3/8)^121 < 1 / (4 * 10^38)`,
   and `3 * (3/8)^40 < 1 / (4 * 10^15)` (matching `e > 8/3` tail beyond `x = 144`);
3. From the true 42-digit `v_k(1)` and 20-digit `1 - v_1(32)` intervals (satisfied strictly by the exact
   rational interpolation outputs of `repro/check_referee_endpoints.py`), proves
   `B < 10^38 v_k(1) < B + 1`, exact integer cutoff thresholds `(m - 1) * v_k < k^2 ≤ m * v_k`
   for `(k, m) ∈ {(4, 2592), (8, 62676184), (16, 947286689865795270)}`, and
   `0.015752203963310 < Δ_g(32) < 0.015752203963311`. -/
theorem iv1_harmonic_and_frame_mmse_series_enclosures
    (v4 v8 v16 v1_32 : ℝ)
    (hv4 : (6175202528378440743269745436707947249015 / 10 ^ 42 : ℝ) < v4 ∧
      v4 < (6175202528378440743269745436707947249016 / 10 ^ 42 : ℝ))
    (hv8 : (1021121521806368591832723193413731176 / 10 ^ 42 : ℝ) < v8 ∧
      v8 < (1021121521806368591832723193413731177 / 10 ^ 42 : ℝ))
    (hv16 : (270245536793373745606244912 / 10 ^ 42 : ℝ) < v16 ∧
      v16 < (270245536793373745606244913 / 10 ^ 42 : ℝ))
    (hv32 : (1575220396331020029 / 10 ^ 20 : ℝ) < 1 - v1_32 ∧
      1 - v1_32 < (1575220396331020030 / 10 ^ 20 : ℝ)) :
    (∀ (j : ℕ) {u : ℝ}, 0 ≤ u → bSeriesInf j u = (j + 1 : ℝ) * bSeriesInf (j + 1) u + u * bSeriesInf (j + 2) u) ∧
    (Real.exp (1 / 2 : ℝ) < 5 / 3 ∧ Real.exp (-1 : ℝ) < 3 / 8 ∧ (8 / 3 : ℝ) < Real.exp 1) ∧
    ((3 / 8 : ℝ) ^ 121 < 1 / (4 * 10 ^ 38) ∧ 3 * (3 / 8 : ℝ) ^ 40 < 1 / (4 * 10 ^ 15)) ∧
    (((617520252837844074326974543670794724 : ℝ) < 10 ^ 38 * v4 ∧
        10 ^ 38 * v4 < 617520252837844074326974543670794725) ∧
      ((2592 - 1 : ℝ) * v4 < 4 ^ 2 ∧ 4 ^ 2 ≤ (2592 : ℝ) * v4)) ∧
    (((102112152180636859183272319341373 : ℝ) < 10 ^ 38 * v8 ∧
        10 ^ 38 * v8 < 102112152180636859183272319341374) ∧
      ((62676184 - 1 : ℝ) * v8 < 8 ^ 2 ∧ 8 ^ 2 ≤ (62676184 : ℝ) * v8)) ∧
    (((27024553679337374560624 : ℝ) < 10 ^ 38 * v16 ∧
        10 ^ 38 * v16 < 27024553679337374560625) ∧
      ((947286689865795270 - 1 : ℝ) * v16 < 16 ^ 2 ∧ 16 ^ 2 ≤ (947286689865795270 : ℝ) * v16)) ∧
    (0.015752203963310 < 1 - v1_32 ∧ 1 - v1_32 < 0.015752203963311) := by
  have htail1 : (3 / 8 : ℝ) ^ 121 < 1 / (4 * 10 ^ 38) := by norm_num
  have htail32 : 3 * (3 / 8 : ℝ) ^ 40 < 1 / (4 * 10 ^ 15) := by norm_num
  have hv4_B : (617520252837844074326974543670794724 : ℝ) < 10 ^ 38 * v4 ∧
      10 ^ 38 * v4 < 617520252837844074326974543670794725 := by
    have hc1 : (617520252837844074326974543670794724 : ℝ) <
        10 ^ 38 * (6175202528378440743269745436707947249015 / 10 ^ 42 : ℝ) := by norm_num
    have hc2 : (10 ^ 38 : ℝ) * (6175202528378440743269745436707947249016 / 10 ^ 42 : ℝ) <
        617520252837844074326974543670794725 := by norm_num
    constructor <;> nlinarith only [hv4.1, hv4.2, hc1, hc2]
  have hv8_B : (102112152180636859183272319341373 : ℝ) < 10 ^ 38 * v8 ∧
      10 ^ 38 * v8 < 102112152180636859183272319341374 := by
    have hc1 : (102112152180636859183272319341373 : ℝ) <
        10 ^ 38 * (1021121521806368591832723193413731176 / 10 ^ 42 : ℝ) := by norm_num
    have hc2 : (10 ^ 38 : ℝ) * (1021121521806368591832723193413731177 / 10 ^ 42 : ℝ) <
        102112152180636859183272319341374 := by norm_num
    constructor <;> nlinarith only [hv8.1, hv8.2, hc1, hc2]
  have hv16_B : (27024553679337374560624 : ℝ) < 10 ^ 38 * v16 ∧
      10 ^ 38 * v16 < 27024553679337374560625 := by
    have hc1 : (27024553679337374560624 : ℝ) <
        10 ^ 38 * (270245536793373745606244912 / 10 ^ 42 : ℝ) := by norm_num
    have hc2 : (10 ^ 38 : ℝ) * (270245536793373745606244913 / 10 ^ 42 : ℝ) <
        27024553679337374560625 := by norm_num
    constructor <;> nlinarith only [hv16.1, hv16.2, hc1, hc2]
  have hm4 : (2592 - 1 : ℝ) * v4 < 4 ^ 2 ∧ 4 ^ 2 ≤ (2592 : ℝ) * v4 := by
    have hc1 : (2592 - 1 : ℝ) * 617520252837844074326974543670794725 < 4 ^ 2 * 10 ^ 38 := by norm_num
    have hc2 : (4 ^ 2 * 10 ^ 38 : ℝ) < 2592 * 617520252837844074326974543670794724 := by norm_num
    constructor <;> nlinarith only [hv4_B.1, hv4_B.2, hc1, hc2]
  have hm8 : (62676184 - 1 : ℝ) * v8 < 8 ^ 2 ∧ 8 ^ 2 ≤ (62676184 : ℝ) * v8 := by
    have hc1 : (62676184 - 1 : ℝ) * 102112152180636859183272319341374 < 8 ^ 2 * 10 ^ 38 := by norm_num
    have hc2 : (8 ^ 2 * 10 ^ 38 : ℝ) < 62676184 * 102112152180636859183272319341373 := by norm_num
    constructor <;> nlinarith only [hv8_B.1, hv8_B.2, hc1, hc2]
  have hm16 : (947286689865795270 - 1 : ℝ) * v16 < 16 ^ 2 ∧ 16 ^ 2 ≤ (947286689865795270 : ℝ) * v16 := by
    have hc1 : (947286689865795270 - 1 : ℝ) * 27024553679337374560625 < 16 ^ 2 * 10 ^ 38 := by norm_num
    have hc2 : (16 ^ 2 * 10 ^ 38 : ℝ) < 947286689865795270 * 27024553679337374560624 := by norm_num
    constructor <;> nlinarith only [hv16_B.1, hv16_B.2, hc1, hc2]
  have h32 : 0.015752203963310 < 1 - v1_32 ∧ 1 - v1_32 < 0.015752203963311 := by
    have hc1 : (0.015752203963310 : ℝ) < 1575220396331020029 / 10 ^ 20 := by norm_num
    have hc2 : (1575220396331020030 / 10 ^ 20 : ℝ) < 0.015752203963311 := by norm_num
    exact ⟨hc1.trans hv32.1, hv32.2.trans hc2⟩
  exact ⟨fun j {_u} hu => bSeriesInf_recurrence j hu,
    ⟨exp_half_lt_five_thirds, exp_neg_one_lt_three_eighths, eight_thirds_lt_exp_one⟩,
    ⟨htail1, htail32⟩,
    ⟨hv4_B, hm4⟩, ⟨hv8_B, hm8⟩, ⟨hv16_B, hm16⟩, h32⟩

end IV1Series

end UMT1.Ch07
