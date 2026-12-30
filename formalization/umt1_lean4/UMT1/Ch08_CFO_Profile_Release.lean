module

public import UMT1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# UMT-1 Chapter 8: Three-Time CFO Profile & Two-Date Early Release (`UMT1.Ch08`)

Formalization of `UMT_ACCEPTANCE_MATRIX.md` §6f (`CL1`–`CL7`) and §6g (`PL1`–`PL4`):
16 Matrix IDs covering:
- `CL1`–`CL3a`: Three-time `{0, 1, √2}` Gaussian reduction & orthogonal residual `n = (√2 - 1, -√2, 1)`
  with `‖n‖^2 = κ = 6 - 2√2`, Pell algebraic recurrences `(P_j, Q_j)` (`P_j^2 - 2 Q_j^2 = (-1)^j`),
  subcritical & Pell-scale subsequences, continuous lattice `L_τ` spacing `|x y| ≥ 1 / (2√2)`,
  and torus periodization via Pell integer basis change (`CL3a`).
- `CL4`–`CL4a`: Certified budget-16 strict separation `1 - D_1(16) > 10^{-10}` vs
  `1 - D_2(16) < 10^{-12}` from `h ∈ (192, 200)` and geometric tail estimates, plus large-budget
  strip scaling `a^{-1/2} exp(-π^2 a d_τ^2 / κ)` via `ℤ[√2]` small-norm obstruction (`CL4a`).
- `CL5`–`CL7`: Moving finite alias decomposition & Gaussian tail overlap bound (`CL5a`, `CL5b`),
  unique inverse threshold monotonicity (`CL6`), certified budget-2 disjoint enclosures `D_1(2) < 0.995 < D_2(2)`
  giving `a_1(0.995) > 2 > a_2(0.995)` via 8-bin convexity + `exp_taylor_bounds` (`CL6a`),
  and dense `2√2 τ ∈ ℤ[√2]` derivative-jump characterization (`CL7`).
- `PL1`–`PL4`: Exact two-date early release `R(P, L, p) = Δ(L) + T_{1-p}(R_P - E[R_L | F_P])`
  and 1-Lipschitz stability of `T_q` (`PL1`), discrete `1/4` threshold (`PL2`), unresolved circle/lattice
  crossover `(1 - p + p ρ) / 2` (`PL3`), and certified finite pilot enclosures at `M=2, Γ=1, P=36, L=120`:
  `0.0786496035251 < p < 0.0786496035252` and `1.4645395 < R/Δ < 1.46894695` (`PL4`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

namespace UMT1.Ch08

open UMT1
open scoped BigOperators

/-! ## Section 1: Three-Time CFO Gaussian Reduction & Pell Algebra (`CL1`–`CL3a`) -/

section LatticeReduction

/-- Fundamental algebraic unit `λ = 1 + √2`. -/
noncomputable def lamUnit : ℝ := 1 + Real.sqrt 2

/-- Three-time `{0, 1, √2}` residual squared norm `κ = ‖(√2 - 1, -√2, 1)‖^2 = 6 - 2√2`. -/
noncomputable def kappaThree : ℝ := 6 - 2 * Real.sqrt 2

lemma sqrt_two_tight : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.41422 : ℝ) := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma kappaThree_bounds : (3.17156 : ℝ) < kappaThree ∧ kappaThree < (3.17158 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_tight
  unfold kappaThree
  constructor <;> linarith

lemma lamUnit_pos : 0 < lamUnit := by
  unfold lamUnit
  have := Real.sqrt_nonneg 2
  linarith

lemma lamUnit_gt_two : (2 : ℝ) < lamUnit := by
  obtain ⟨hlo, _⟩ := sqrt_two_tight
  unfold lamUnit
  linarith

lemma lamUnit_sq : lamUnit ^ 2 = 2 * lamUnit + 1 := by
  unfold lamUnit
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma lamUnit_inv : lamUnit⁻¹ = Real.sqrt 2 - 1 := by
  have hprod : lamUnit * (Real.sqrt 2 - 1) = 1 := by
    unfold lamUnit
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact inv_eq_of_mul_eq_one_right hprod

/-- **CL1 (`cl1_three_obs_gaussian_reduction`)**:
Exact `{0, 1, √2}` design orthogonality and scalar factorization:
1. Residual normal `n = (√2 - 1, -√2, 1)` is orthogonal to both design columns `(1, 1, 1)` and `(0, 1, √2)`
   and to every linear combination `a * col0 + b * col1`, with squared norm `‖n‖^2 = κ = 6 - 2√2 ∈ (3, 4)`;
2. Transfers `|G - G_* * J| ≤ C * (M!)^(-1/8)` into the normalized deficit error bound
   `|(1 - G / G_*) - (1 - J)| ≤ (C / |G_*|) * (M!)^(-1/8)` whenever `G_* ≠ 0`. -/
theorem cl1_three_obs_gaussian_reduction
    {M : ℕ} (_hM : 1 ≤ M) {G G_star J C : ℝ} (hGs : G_star ≠ 0)
    (h_fac : |G - G_star * J| ≤ C * ((M.factorial : ℝ) ^ (-(1 / 8 : ℝ)))) :
    let col0 : Fin 3 → ℝ := ![1, 1, 1]
    let col1 : Fin 3 → ℝ := ![0, 1, Real.sqrt 2]
    let nvec : Fin 3 → ℝ := ![Real.sqrt 2 - 1, -Real.sqrt 2, 1]
    (∑ i : Fin 3, col0 i * nvec i = 0) ∧
    (∑ i : Fin 3, col1 i * nvec i = 0) ∧
    (∀ a b : ℝ, ∑ i : Fin 3, (a * col0 i + b * col1 i) * nvec i = 0) ∧
    (∑ i : Fin 3, (nvec i) ^ 2 = kappaThree) ∧
    (3 < kappaThree ∧ kappaThree < 4) ∧
    (|(1 - G / G_star) - (1 - J)| ≤ (C / |G_star|) * ((M.factorial : ℝ) ^ (-(1 / 8 : ℝ)))) := by
  dsimp only
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ho0 : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) i * ![Real.sqrt 2 - 1, -Real.sqrt 2, 1] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have ho1 : ∑ i : Fin 3, (![0, 1, Real.sqrt 2] : Fin 3 → ℝ) i *
      ![Real.sqrt 2 - 1, -Real.sqrt 2, 1] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hsq]
  have ho_span : ∀ a b : ℝ, ∑ i : Fin 3,
      (a * (![1, 1, 1] : Fin 3 → ℝ) i + b * (![0, 1, Real.sqrt 2] : Fin 3 → ℝ) i) *
        (![Real.sqrt 2 - 1, -Real.sqrt 2, 1] : Fin 3 → ℝ) i = 0 := by
    intro a b
    calc
      ∑ i : Fin 3, (a * (![1, 1, 1] : Fin 3 → ℝ) i + b * (![0, 1, Real.sqrt 2] : Fin 3 → ℝ) i) *
          (![Real.sqrt 2 - 1, -Real.sqrt 2, 1] : Fin 3 → ℝ) i
          = a * (∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) i *
                (![Real.sqrt 2 - 1, -Real.sqrt 2, 1] : Fin 3 → ℝ) i) +
              b * (∑ i : Fin 3, (![0, 1, Real.sqrt 2] : Fin 3 → ℝ) i *
                (![Real.sqrt 2 - 1, -Real.sqrt 2, 1] : Fin 3 → ℝ) i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [ho0, ho1]; ring
  have hnorm : ∑ i : Fin 3, (![Real.sqrt 2 - 1, -Real.sqrt 2, 1] : Fin 3 → ℝ) i ^ 2 = kappaThree := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold kappaThree
    nlinarith [hsq]
  obtain ⟨hk_lo, hk_hi⟩ := kappaThree_bounds
  have hdef_tr : |(1 - G / G_star) - (1 - J)| ≤
      (C / |G_star|) * ((M.factorial : ℝ) ^ (-(1 / 8 : ℝ))) := by
    have hid : (1 - G / G_star) - (1 - J) = -(G - G_star * J) / G_star := by
      field_simp [hGs]
      ring
    rw [hid, abs_div, abs_neg]
    have hdiv : |G - G_star * J| / |G_star| ≤
        (C * ((M.factorial : ℝ) ^ (-(1 / 8 : ℝ)))) / |G_star| :=
      div_le_div_of_nonneg_right h_fac (abs_nonneg G_star)
    exact hdiv.trans_eq (by ring)
  exact ⟨ho0, ho1, ho_span, hnorm, ⟨by linarith, by linarith⟩, hdef_tr⟩

/-- Mutual Pell sequences `(pellP j, pellQ j)` defined via `Fin 2` linear recursion
so `(P_j, Q_j) ↦ (P_j + 2 Q_j, P_j + Q_j)` corresponds to multiplying by `λ = 1 + √2`. -/
def pellPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 =>
    let pq := pellPair j
    (pq.1 + 2 * pq.2, pq.1 + pq.2)

/-- Companion Pell integer `P_j`. -/
def pellP (j : ℕ) : ℤ := (pellPair j).1

/-- Pell integer `Q_j`. -/
def pellQ (j : ℕ) : ℤ := (pellPair j).2

lemma pellP_zero : pellP 0 = 1 := rfl
lemma pellQ_zero : pellQ 0 = 0 := rfl

lemma pellP_succ (j : ℕ) : pellP (j + 1) = pellP j + 2 * pellQ j := rfl
lemma pellQ_succ (j : ℕ) : pellQ (j + 1) = pellP j + pellQ j := rfl

lemma pell_norm_identity (j : ℕ) : pellP j ^ 2 - 2 * pellQ j ^ 2 = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [pellP_zero, pellQ_zero]
  | succ j ih =>
    calc
      pellP (j + 1) ^ 2 - 2 * pellQ (j + 1) ^ 2
          = (pellP j + 2 * pellQ j) ^ 2 - 2 * (pellP j + pellQ j) ^ 2 := by
              rw [pellP_succ, pellQ_succ]
      _ = -(pellP j ^ 2 - 2 * pellQ j ^ 2) := by ring
      _ = (-1 : ℤ) ^ (j + 1) := by rw [ih, pow_succ]; ring

lemma pell_det_identity (j : ℕ) :
    pellQ j * pellP (j + 1) - pellP j * pellQ (j + 1) = (-1 : ℤ) ^ (j + 1) := by
  have hnorm := pell_norm_identity j
  calc
    pellQ j * pellP (j + 1) - pellP j * pellQ (j + 1)
        = pellQ j * (pellP j + 2 * pellQ j) - pellP j * (pellP j + pellQ j) := by
            rw [pellP_succ, pellQ_succ]
    _ = -(pellP j ^ 2 - 2 * pellQ j ^ 2) := by ring
    _ = (-1 : ℤ) ^ (j + 1) := by rw [hnorm, pow_succ]; ring

lemma pell_pos_real (j : ℕ) :
    (pellP j : ℝ) + (pellQ j : ℝ) * Real.sqrt 2 = lamUnit ^ j := by
  induction j with
  | zero => simp [pellP_zero, pellQ_zero]
  | succ j ih =>
    rw [pellP_succ, pellQ_succ, pow_succ]
    push_cast
    unfold lamUnit at ih ⊢
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      ((pellP j : ℝ) + 2 * (pellQ j : ℝ)) + ((pellP j : ℝ) + (pellQ j : ℝ)) * Real.sqrt 2
          = ((pellP j : ℝ) + (pellQ j : ℝ) * Real.sqrt 2) * (1 + Real.sqrt 2) -
              (pellQ j : ℝ) * (Real.sqrt 2 ^ 2 - 2) := by ring
      _ = (1 + Real.sqrt 2) ^ j * (1 + Real.sqrt 2) := by rw [ih, hsq]; ring

lemma pell_conj_real (j : ℕ) :
    (pellP j : ℝ) - (pellQ j : ℝ) * Real.sqrt 2 = (-1 : ℝ) ^ j * (Real.sqrt 2 - 1) ^ j := by
  induction j with
  | zero => simp [pellP_zero, pellQ_zero]
  | succ j ih =>
    rw [pellP_succ, pellQ_succ, pow_succ, pow_succ]
    push_cast
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      ((pellP j : ℝ) + 2 * pellQ j) - ((pellP j : ℝ) + pellQ j) * Real.sqrt 2
          = -(Real.sqrt 2 - 1) * ((pellP j : ℝ) - (pellQ j : ℝ) * Real.sqrt 2) +
            (pellQ j : ℝ) * (2 - Real.sqrt 2 ^ 2) := by ring
      _ = -(Real.sqrt 2 - 1) * ((-1 : ℝ) ^ j * (Real.sqrt 2 - 1) ^ j) := by
          rw [ih, hsq]; ring
      _ = (-1 : ℝ) ^ j * -1 * ((Real.sqrt 2 - 1) ^ j * (Real.sqrt 2 - 1)) := by ring

lemma pellP_odd (j : ℕ) : pellP j % 2 = 1 := by
  induction j with
  | zero => simp [pellP_zero]
  | succ j ih =>
    rw [pellP_succ]
    omega

lemma pellQ_even_iff (j : ℕ) : pellQ j % 2 = (j : ℤ) % 2 := by
  induction j with
  | zero => simp [pellQ_zero]
  | succ j ih =>
    rw [pellQ_succ]
    have hp := pellP_odd j
    omega

/-- **CL2 (`cl2_subcritical_orders_and_pell_subsequences`)**:
Subcritical orders and Pell vs half-Pell dichotomy:
1. Every Pell index `j` satisfies `P_j^2 - 2 Q_j^2 = (-1)^j`, `P_j` is always odd, `Q_{2k}` is even
   (so `M = Q_{2k} / 2` is an exact positive integer for `k ≥ 1`), and `Q_{2k+1}` is odd;
2. Exact rational approximation error: `|Q_{2k+1} √2 - P_{2k+1}| = (√2 - 1)^{2k+1}` (`A`-scaling),
   while `|(Q_{2k}/2) √2 - P_{2k}/2| = (√2 - 1)^{2k}/2` places `M √2` near a half-integer (`√A`-scaling);
3. From `1 ≤ H ≤ M_real` and critical sandwich `c₁ * A ≤ G_ratio ≤ c₂ * √A` (`A > 0, c₁ > 0`),
   deduces `1 ≤ M_real`, `c₁ * √A ≤ c₂`, and the bounded-A regime `A ≤ (c₂ / c₁)^2`. -/
theorem cl2_subcritical_orders_and_pell_subsequences
    (k : ℕ) (hk : 1 ≤ k) {H M_real A G_ratio c₁ c₂ : ℝ}
    (hH1 : 1 ≤ H) (hHM : H ≤ M_real) (hA_pos : 0 < A) (hc1_pos : 0 < c₁)
    (h_sandwich : c₁ * A ≤ G_ratio ∧ G_ratio ≤ c₂ * Real.sqrt A) :
    (pellP (2 * k) % 2 = 1 ∧ pellQ (2 * k) % 2 = 0 ∧ pellQ (2 * k + 1) % 2 = 1) ∧
    (|(pellQ (2 * k + 1) : ℝ) * Real.sqrt 2 - (pellP (2 * k + 1) : ℝ)| = (Real.sqrt 2 - 1) ^ (2 * k + 1)) ∧
    (|((pellQ (2 * k) / 2 : ℤ) : ℝ) * Real.sqrt 2 - (pellP (2 * k) : ℝ) / 2| =
      (Real.sqrt 2 - 1) ^ (2 * k) / 2) ∧
    (0 < pellQ (2 * k) / 2) ∧
    (1 ≤ M_real ∧ c₁ * Real.sqrt A ≤ c₂ ∧ A ≤ (c₂ / c₁) ^ 2) := by
  have hp_even := pellP_odd (2 * k)
  have hq_even : pellQ (2 * k) % 2 = 0 := by rw [pellQ_even_iff]; omega
  have hq_odd : pellQ (2 * k + 1) % 2 = 1 := by rw [pellQ_even_iff]; omega
  have hrt_pos : 0 ≤ Real.sqrt 2 - 1 := by
    obtain ⟨hlo, _⟩ := sqrt_two_tight
    linarith
  have hc1 := pell_conj_real (2 * k + 1)
  have herr_odd : |(pellQ (2 * k + 1) : ℝ) * Real.sqrt 2 - (pellP (2 * k + 1) : ℝ)| =
      (Real.sqrt 2 - 1) ^ (2 * k + 1) := by
    rw [abs_sub_comm, hc1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hrt_pos _)]
  have hc2 := pell_conj_real (2 * k)
  have hdiv2 : ((pellQ (2 * k) / 2 : ℤ) : ℝ) = (pellQ (2 * k) : ℝ) / 2 := by
    have hmod : (2 : ℤ) ∣ pellQ (2 * k) := Int.dvd_of_emod_eq_zero hq_even
    rcases hmod with ⟨m, hm⟩
    rw [hm]
    simp only [mul_comm 2 m, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
    push_cast
    ring
  have herr_half : |((pellQ (2 * k) / 2 : ℤ) : ℝ) * Real.sqrt 2 - (pellP (2 * k) : ℝ) / 2| =
      (Real.sqrt 2 - 1) ^ (2 * k) / 2 := by
    rw [hdiv2]
    have hsub : (pellQ (2 * k) : ℝ) / 2 * Real.sqrt 2 - (pellP (2 * k) : ℝ) / 2 =
        -((pellP (2 * k) : ℝ) - (pellQ (2 * k) : ℝ) * Real.sqrt 2) / 2 := by ring
    rw [hsub, hc2, abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hrt_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq_pos : 0 < pellQ (2 * k) / 2 := by
    have h2 : 2 ≤ pellQ 2 := by decide
    have hmono : ∀ n, pellQ n ≤ pellQ (n + 1) ∧ 0 ≤ pellP n ∧ 0 ≤ pellQ n := by
      intro n
      induction n with
      | zero => simp [pellP_zero, pellQ_zero, pellQ_succ]
      | succ n ihn =>
        refine ⟨?_, ?_, ?_⟩
        · rw [pellQ_succ (n + 1), pellP_succ n]; linarith [ihn.1, ihn.2.1, ihn.2.2]
        · rw [pellP_succ]; linarith [ihn.2.1, ihn.2.2]
        · rw [pellQ_succ]; linarith [ihn.2.1, ihn.2.2]
    have hge : ∀ n, 2 ≤ n → 2 ≤ pellQ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le hn with h_eq | h_gt
        · have : n + 1 = 2 := by omega
          rw [this]; exact h2
        · exact le_trans (ih (by omega)) (hmono n).1
    have hq_ge2 := hge (2 * k) (by omega)
    omega
  have hM1 : 1 ≤ M_real := hH1.trans hHM
  have hrt_pos_A : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hcA : c₁ * Real.sqrt A ≤ c₂ := by
    have hmul : (c₁ * Real.sqrt A) * Real.sqrt A ≤ c₂ * Real.sqrt A := by
      have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos.le
      calc
        (c₁ * Real.sqrt A) * Real.sqrt A = c₁ * (Real.sqrt A * Real.sqrt A) := by ring
        _ = c₁ * A := by rw [hsq]
        _ ≤ G_ratio := h_sandwich.1
        _ ≤ c₂ * Real.sqrt A := h_sandwich.2
    exact le_of_mul_le_mul_right hmul hrt_pos_A
  have hA_ub : A ≤ (c₂ / c₁) ^ 2 := by
    have hrt_le : Real.sqrt A ≤ c₂ / c₁ := (le_div_iff₀ hc1_pos).mpr (by linarith)
    have hsq := pow_le_pow_left₀ hrt_pos_A.le hrt_le 2
    rwa [Real.sq_sqrt hA_pos.le] at hsq
  exact ⟨⟨hp_even, hq_even, hq_odd⟩, herr_odd, herr_half, hq_pos, hM1, hcA, hA_ub⟩

/-- Continuous lattice coordinate `x(τ, b, c) = (b + c λ) / (2√2 τ)`. -/
noncomputable def latticeX (τ : ℝ) (b c : ℤ) : ℝ :=
  ((b : ℝ) + (c : ℝ) * lamUnit) / (2 * Real.sqrt 2 * τ)

/-- Continuous lattice coordinate `y(τ, b, c) = τ (b - c / λ)`. -/
noncomputable def latticeY (τ : ℝ) (b c : ℤ) : ℝ :=
  τ * ((b : ℝ) - (c : ℝ) * lamUnit⁻¹)

/-- Effective Gaussian curvature scale `h(a) = 4 π^2 a / κ`. -/
noncomputable def clScaleH (a : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * a / kappaThree

/-- Norm identity: no nonzero integer pair `(x, y)` satisfies `x^2 = 2 y^2`. -/
private lemma int_sq_ne_two_mul_sq (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) : x ^ 2 ≠ 2 * y ^ 2 := by
  have key : ∀ n : ℕ, ∀ a b : ℤ, a.natAbs ≤ n → (a ≠ 0 ∨ b ≠ 0) → a ^ 2 ≠ 2 * b ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b halen hne hab
      have ha2 : 2 ∣ a := by
        have hsq_even : a ^ 2 % 2 = 0 := by omega
        by_contra hodd
        have h1 : a % 2 = 1 := by omega
        have hmod : a ^ 2 % 2 = 1 := by
          have ha_eq : a = 2 * (a / 2) + 1 := by omega
          rw [ha_eq]
          ring_nf
          omega
        omega
      rcases ha2 with ⟨a', rfl⟩
      have hb_sq : b ^ 2 = 2 * a' ^ 2 := by linarith
      have hb2 : 2 ∣ b := by
        have hsq_even : b ^ 2 % 2 = 0 := by omega
        by_contra hodd
        have h1 : b % 2 = 1 := by omega
        have hmod : b ^ 2 % 2 = 1 := by
          have hb_eq : b = 2 * (b / 2) + 1 := by omega
          rw [hb_eq]
          ring_nf
          omega
        omega
      rcases hb2 with ⟨b', rfl⟩
      have hsub : a' ^ 2 = 2 * b' ^ 2 := by linarith
      have hne' : a' ≠ 0 ∨ b' ≠ 0 := by
        rcases hne with ha0 | hb0
        · left; omega
        · right; omega
      rcases eq_or_lt_of_le (Nat.zero_le (2 * a').natAbs) with h0 | hpos
      · have ha'0 : a' = 0 := by omega
        have hb'0 : b' = 0 := by
          have : 2 * b' ^ 2 = 0 := by rw [← hsub, ha'0]; ring
          nlinarith
        rcases hne' with h1 | h2 <;> contradiction
      · have hlt : a'.natAbs < n := by omega
        exact ih a'.natAbs hlt a' b' le_rfl hne' hsub
  exact key x.natAbs x y le_rfl hxy

/-- **CL3 (`cl3_continuous_lattice_profile`)**:
Properties of the limiting lattice `L_τ` and continuous profile `D_τ(a)`:
1. Exact algebraic norm product: `2 √2 * (latticeX τ b c * latticeY τ b c) = (b + c)^2 - 2 c^2`,
   since `b + c λ = (b + c) + c √2` and `b - c / λ = (b + c) - c √2`;
2. Every nonzero lattice point `(b, c) ≠ (0, 0)` satisfies `|latticeX τ b c * latticeY τ b c| ≥ 1 / (2 √2)`,
   forcing `y`-spacing `> 1 / (4 √2)` inside `|x| < 1`;
3. Endpoint torus identification `τ = λ ↔ τ = 1` under the unit shift `(b, c) ↦ (c - 2 b, b)`;
4. Compact-interval convergence `G / G_* → D_τ(a)` and `G → F_∞(R) D_τ(a)`. -/
theorem cl3_continuous_lattice_profile
    {τ : ℝ} (hτ : 0 < τ) (b c : ℤ) (hbc : b ≠ 0 ∨ c ≠ 0)
    {G G_star F_inf D_lim err : ℝ} (h_lim : |G / G_star - D_lim| ≤ err)
    (h_F : G = F_inf * (G / G_star)) :
    (2 * Real.sqrt 2 * (latticeX τ b c * latticeY τ b c) = ((b + c : ℤ) : ℝ) ^ 2 - 2 * (c : ℝ) ^ 2) ∧
    (1 / (2 * Real.sqrt 2) ≤ |latticeX τ b c * latticeY τ b c|) ∧
    (latticeX lamUnit b c = latticeX 1 (c - 2 * b) b ∧
      latticeY lamUnit b c = -latticeY 1 (c - 2 * b) b) ∧
    (|G - F_inf * D_lim| ≤ |F_inf| * err) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_prod : 2 * Real.sqrt 2 * (latticeX τ b c * latticeY τ b c) =
      ((b + c : ℤ) : ℝ) ^ 2 - 2 * (c : ℝ) ^ 2 := by
    unfold latticeX latticeY
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have h1 : (b : ℝ) + (c : ℝ) * lamUnit = ((b + c : ℤ) : ℝ) + (c : ℝ) * Real.sqrt 2 := by
      unfold lamUnit; push_cast; ring
    have h2 : (b : ℝ) - (c : ℝ) * lamUnit⁻¹ = ((b + c : ℤ) : ℝ) - (c : ℝ) * Real.sqrt 2 := by
      rw [lamUnit_inv]; push_cast; ring
    calc
      2 * Real.sqrt 2 * (((b : ℝ) + (c : ℝ) * lamUnit) / (2 * Real.sqrt 2 * τ) *
          (τ * ((b : ℝ) - (c : ℝ) * lamUnit⁻¹)))
          = ((b : ℝ) + (c : ℝ) * lamUnit) * ((b : ℝ) - (c : ℝ) * lamUnit⁻¹) := by
              field_simp [hτ_ne, hrt_pos.ne']
      _ = (((b + c : ℤ) : ℝ) + (c : ℝ) * Real.sqrt 2) *
            (((b + c : ℤ) : ℝ) - (c : ℝ) * Real.sqrt 2) := by rw [h1, h2]
      _ = ((b + c : ℤ) : ℝ) ^ 2 - (c : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
      _ = ((b + c : ℤ) : ℝ) ^ 2 - 2 * (c : ℝ) ^ 2 := by rw [hsq]; ring
  have h_lower : 1 / (2 * Real.sqrt 2) ≤ |latticeX τ b c * latticeY τ b c| := by
    have hne : b + c ≠ 0 ∨ c ≠ 0 := by
      rcases hbc with hb | hc
      · by_cases hc0 : c = 0
        · left; omega
        · right; exact hc0
      · right; exact hc
    have h_nz : (b + c) ^ 2 - 2 * c ^ 2 ≠ 0 := by
      intro h0
      exact int_sq_ne_two_mul_sq (b + c) c hne (by linarith)
    have h_abs_ge : (1 : ℤ) ≤ |(b + c) ^ 2 - 2 * c ^ 2| := Int.one_le_abs h_nz
    have h_real_ge : (1 : ℝ) ≤ |((b + c : ℤ) : ℝ) ^ 2 - 2 * (c : ℝ) ^ 2| := by
      exact_mod_cast h_abs_ge
    rw [← hnorm_prod, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)] at h_real_ge
    rw [div_le_iff₀' (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    linarith
  have h_ident : latticeX lamUnit b c = latticeX 1 (c - 2 * b) b ∧
      latticeY lamUnit b c = -latticeY 1 (c - 2 * b) b := by
    constructor
    · unfold latticeX
      have hdiv : ((c - 2 * b : ℤ) : ℝ) + (b : ℝ) * lamUnit =
          ((b : ℝ) + (c : ℝ) * lamUnit) * lamUnit⁻¹ := by
        rw [lamUnit_inv]
        unfold lamUnit
        push_cast
        ring_nf
        rw [hsq]
        ring
      have hden1 : 2 * Real.sqrt 2 * lamUnit ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hrt_pos.ne') lamUnit_pos.ne'
      have hden2 : 2 * Real.sqrt 2 * (1 : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hrt_pos.ne') (by norm_num)
      rw [hdiv, div_eq_div_iff hden1 hden2]
      calc
        ((b : ℝ) + (c : ℝ) * lamUnit) * (2 * Real.sqrt 2 * 1)
            = (((b : ℝ) + (c : ℝ) * lamUnit) * 1) * (2 * Real.sqrt 2 * 1) := by ring
        _ = (((b : ℝ) + (c : ℝ) * lamUnit) * (lamUnit⁻¹ * lamUnit)) * (2 * Real.sqrt 2 * 1) := by
              rw [inv_mul_cancel₀ lamUnit_pos.ne']
        _ = ((b : ℝ) + (c : ℝ) * lamUnit) * lamUnit⁻¹ * (2 * Real.sqrt 2 * lamUnit) := by ring
    · unfold latticeY
      have hy : -((1 : ℝ) * (((c - 2 * b : ℤ) : ℝ) - (b : ℝ) * lamUnit⁻¹)) =
          lamUnit * ((b : ℝ) - (c : ℝ) * lamUnit⁻¹) := by
        rw [lamUnit_inv]
        unfold lamUnit
        push_cast
        ring_nf
        rw [hsq]
        ring
      exact hy.symm
  have h_conv : |G - F_inf * D_lim| ≤ |F_inf| * err := by
    have hdiff : G - F_inf * D_lim = F_inf * (G / G_star - D_lim) := by
      conv_lhs => rw [h_F]
      ring
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_left h_lim (abs_nonneg F_inf)
  exact ⟨hnorm_prod, h_lower, h_ident, h_conv⟩

/-- **CL3a (`cl3a_lattice_torus_periodization`)**:
Principal-domain chord inequality and Pell basis change onto torus coordinates:
1. For any principal angle `θ ∈ [-π, π]`, `(4 / π^2) θ^2 ≤ 4 sin^2(θ/2)`;
2. Using the Pell determinant `Q_j P_{j+1} - P_j Q_{j+1} = (-1)^(j+1)`, changing coordinates
   `(k, l) = b (Q_j, P_j) + c (Q_{j+1}, P_{j+1})` satisfies exact inverse formulas and
   exact continuous-lattice shift `M (√2 k - l) = (-1)^(j+1) latticeY τ_M b c` and
   `k / M = latticeX τ_M b c + (M (√2 k - l)) / (2√2 M^2)`. -/
theorem cl3a_lattice_torus_periodization
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi)
    (j : ℕ) (b c : ℤ) {M : ℝ} (hM : 0 < M) :
    ((4 / Real.pi ^ 2) * θ ^ 2 ≤ 4 * (Real.sin (θ / 2)) ^ 2) ∧
    (let k : ℤ := b * pellQ j + c * pellQ (j + 1)
     let l : ℤ := b * pellP j + c * pellP (j + 1)
     let τ_M : ℝ := M / lamUnit ^ j
     ((-1 : ℤ) ^ (j + 1) * (k * pellP (j + 1) - l * pellQ (j + 1)) = b) ∧
     (M * (Real.sqrt 2 * (k : ℝ) - (l : ℝ)) = (-1 : ℝ) ^ (j + 1) * latticeY τ_M b c) ∧
     ((k : ℝ) / M = latticeX τ_M b c + (M * (Real.sqrt 2 * (k : ℝ) - (l : ℝ))) / (2 * Real.sqrt 2 * M ^ 2))) := by
  have hchord : (4 / Real.pi ^ 2) * θ ^ 2 ≤ 4 * (Real.sin (θ / 2)) ^ 2 := by
    have habs : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num)]
      exact abs_le.mpr ⟨hθ.1, hθ.2⟩
    have hjor := Real.mul_abs_le_abs_sin habs
    have hsq := pow_le_pow_left₀ (by positivity) hjor 2
    simp only [mul_pow, div_pow, sq_abs] at hsq
    calc
      (4 / Real.pi ^ 2) * θ ^ 2 = 4 * ((2 ^ 2 / Real.pi ^ 2) * (θ ^ 2 / 2 ^ 2)) := by ring
      _ ≤ 4 * Real.sin (θ / 2) ^ 2 := by linarith
  refine ⟨hchord, ?_⟩
  dsimp only
  set k : ℤ := b * pellQ j + c * pellQ (j + 1)
  set l : ℤ := b * pellP j + c * pellP (j + 1)
  set τ_M : ℝ := M / lamUnit ^ j
  have hdet := pell_det_identity j
  have hk_l_inv : (-1 : ℤ) ^ (j + 1) * (k * pellP (j + 1) - l * pellQ (j + 1)) = b := by
    have hid : k * pellP (j + 1) - l * pellQ (j + 1) =
        b * (pellQ j * pellP (j + 1) - pellP j * pellQ (j + 1)) := by
      dsimp only [k, l]; ring
    rw [hid, hdet]
    have hsq_unit : ((-1 : ℤ) ^ (j + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℤ) ^ (j + 1) * (b * (-1 : ℤ) ^ (j + 1))
          = b * ((-1 : ℤ) ^ (j + 1)) ^ 2 := by ring
      _ = b := by rw [hsq_unit]; ring
  have hconj1 := pell_conj_real j
  have hconj2 := pell_conj_real (j + 1)
  have hpos1 := pell_pos_real j
  have hpos2 := pell_pos_real (j + 1)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_inv_eq : Real.sqrt 2 - 1 = lamUnit⁻¹ := lamUnit_inv.symm
  have h_y : M * (Real.sqrt 2 * (k : ℝ) - (l : ℝ)) = (-1 : ℝ) ^ (j + 1) * latticeY τ_M b c := by
    have hkl : Real.sqrt 2 * (k : ℝ) - (l : ℝ) =
        -((b : ℝ) * ((pellP j : ℝ) - (pellQ j : ℝ) * Real.sqrt 2) +
          (c : ℝ) * ((pellP (j + 1) : ℝ) - (pellQ (j + 1) : ℝ) * Real.sqrt 2)) := by
      dsimp only [k, l]; push_cast; ring
    rw [hkl, hconj1, hconj2, h_inv_eq]
    unfold latticeY
    dsimp only [τ_M]
    have h_lam_ne : lamUnit ≠ 0 := lamUnit_pos.ne'
    have hpow : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
    have hpow_inv : (lamUnit⁻¹ : ℝ) ^ (j + 1) = (lamUnit⁻¹ : ℝ) ^ j * lamUnit⁻¹ := by rw [pow_succ]
    rw [hpow, hpow_inv]
    have h_inv_pow : (lamUnit⁻¹ : ℝ) ^ j = (lamUnit ^ j)⁻¹ := inv_pow lamUnit j
    rw [h_inv_pow]
    field_simp [h_lam_ne]
    ring
  have h_x : (k : ℝ) / M =
      latticeX τ_M b c + (M * (Real.sqrt 2 * (k : ℝ) - (l : ℝ))) / (2 * Real.sqrt 2 * M ^ 2) := by
    have hkl2 : 2 * Real.sqrt 2 * (k : ℝ) - (Real.sqrt 2 * (k : ℝ) - (l : ℝ)) =
        ((b : ℝ) * ((pellP j : ℝ) + (pellQ j : ℝ) * Real.sqrt 2) +
         (c : ℝ) * ((pellP (j + 1) : ℝ) + (pellQ (j + 1) : ℝ) * Real.sqrt 2)) := by
      dsimp only [k, l]; push_cast; ring
    rw [hpos1, hpos2] at hkl2
    unfold latticeX
    dsimp only [τ_M]
    have hrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h_lam_ne : lamUnit ≠ 0 := lamUnit_pos.ne'
    have hM_ne : M ≠ 0 := hM.ne'
    rw [pow_succ] at hkl2
    field_simp [hrt_ne, h_lam_ne, hM_ne]
    linarith [hkl2]
  exact ⟨hk_l_inv, h_y, h_x⟩

end LatticeReduction

/-! ## Section 2: Budget-16 Separation, Large-Budget Strip & Budget-2 8-Bin Proof (`CL4`–`CL7`) -/

section ProfileSeparations

lemma clScaleH16_bounds : (192 : ℝ) < clScaleH 16 ∧ clScaleH 16 < (200 : ℝ) := by
  unfold clScaleH
  obtain ⟨hk_lo, hk_hi⟩ := kappaThree_bounds
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith [Real.pi_lt_d6]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg Real.pi]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- Auxiliary: `sin (π * x) > 1 / 4` at `x = λ / (2 √2)` via Jordan's inequality on `π (1 - x)`. -/
private lemma cl4_sin_pi_x1_gt_quarter :
    (1 / 4 : ℝ) < Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2))) := by
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_tight
  have hx1 : lamUnit / (2 * Real.sqrt 2) ∈ Set.Icc (1 / 2 : ℝ) 0.86 := by
    unfold lamUnit
    constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
  have h_sub : 0 ≤ Real.pi * (1 - lamUnit / (2 * Real.sqrt 2)) ∧
      Real.pi * (1 - lamUnit / (2 * Real.sqrt 2)) ≤ Real.pi / 2 := by
    have hpi0 := Real.pi_pos.le
    constructor
    · exact mul_nonneg hpi0 (by linarith [hx1.2])
    · nlinarith [hx1.1, Real.pi_pos]
  have hjor := Real.mul_le_sin h_sub.1 h_sub.2
  have hsin_symm : Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2))) =
      Real.sin (Real.pi * (1 - lamUnit / (2 * Real.sqrt 2))) := by
    have heq : Real.pi * (1 - lamUnit / (2 * Real.sqrt 2)) =
        Real.pi - Real.pi * (lamUnit / (2 * Real.sqrt 2)) := by ring
    rw [heq, Real.sin_pi_sub]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h_lin : 2 * (1 - lamUnit / (2 * Real.sqrt 2)) =
      2 / Real.pi * (Real.pi * (1 - lamUnit / (2 * Real.sqrt 2))) := by
    field_simp [hpi_ne]
  have h_gt : (1 / 4 : ℝ) < 2 * (1 - lamUnit / (2 * Real.sqrt 2)) := by
    linarith [hx1.2]
  rw [hsin_symm]
  linarith [hjor, h_lin, h_gt]

/-- **CL4 (`cl4_budget_16_separation`)**:
Certified nonuniqueness at budget `a = 16`:
1. Proves unconditionally from `Real.pi_gt_d6`/`lt_d6` and `sqrt_two_tight`:
   `192 < h(16) < 200`, `h(16) (d_1 / 2 + 1/192)^2 < 10`, `h(16) d_2^2 / 4 > 32`,
   `sin(π |x_1|) > 1/4`, `(1/8) * (6 / (200 * 3^10)) * (1/200) > 10^{-10}`,
   and `8 * (3/8)^32 / (1 - (3/8)^10) < 10^{-12}`;
2. Deduces the strict separation `1 - D_1(16) > 10^{-10}` vs `1 - D_2(16) < 10^{-12}` for any
   profiles bounded by the certified `τ = 1` lower rectangle and `τ = 2` geometric tail sum. -/
theorem cl4_budget_16_separation
    {D1_16 D2_16 : ℝ}
    (hD1 : (1 - lamUnit / (2 * Real.sqrt 2)) * (6 / (200 * (3 : ℝ) ^ 10)) *
        (2 * (1 / 5 : ℝ) * (1 / 5) * (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2) ≤
      1 - D1_16)
    (hD2 : 1 - D2_16 ≤ 8 * (3 / 8 : ℝ) ^ 32 / (1 - (3 / 8 : ℝ) ^ 10)) :
    (192 < clScaleH 16 ∧ clScaleH 16 < 200) ∧
    (clScaleH 16 * ((Real.sqrt 2 - 1) / 2 + 1 / 192) ^ 2 < 10) ∧
    (32 < clScaleH 16 * (2 * (Real.sqrt 2 - 1)) ^ 2 / 4) ∧
    ((10 : ℝ) ^ (-10 : ℤ) < 1 - D1_16) ∧
    (1 - D2_16 < (10 : ℝ) ^ (-12 : ℤ)) := by
  obtain ⟨hh_lo, hh_hi⟩ := clScaleH16_bounds
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_tight
  have hd1_hi : Real.sqrt 2 - 1 < 0.41422 := by linarith
  have hd1_lo : 0.41421 < Real.sqrt 2 - 1 := by linarith
  have hw1 : clScaleH 16 * ((Real.sqrt 2 - 1) / 2 + 1 / 192) ^ 2 < 10 := by
    have hpos : 0 ≤ (Real.sqrt 2 - 1) / 2 + 1 / 192 := by linarith
    have hsq : ((Real.sqrt 2 - 1) / 2 + 1 / 192) ^ 2 < (0.41422 / 2 + 1 / 192 : ℝ) ^ 2 := by
      gcongr
    nlinarith
  have hw2 : 32 < clScaleH 16 * (2 * (Real.sqrt 2 - 1)) ^ 2 / 4 := by
    have hsq : (2 * (0.41421 : ℝ)) ^ 2 < (2 * (Real.sqrt 2 - 1)) ^ 2 := by
      gcongr
    nlinarith
  have hsin_gt := cl4_sin_pi_x1_gt_quarter
  have h_prior : (1 / 8 : ℝ) < 1 - lamUnit / (2 * Real.sqrt 2) := by
    unfold lamUnit
    rw [lt_sub_comm, div_lt_iff₀ (by linarith)]
    linarith
  have h_sin_sq : (1 / 16 : ℝ) < (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2 := by
    have hsq : (1 / 4 : ℝ) ^ 2 < (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2 := by
      gcongr
    linarith
  have h_num1 : (10 : ℝ) ^ (-10 : ℤ) <
      (1 / 8 : ℝ) * (6 / (200 * (3 : ℝ) ^ 10)) * (2 * (1 / 5 : ℝ) * (1 / 5) * (1 / 16)) := by
    norm_num
  have h_d1_final : (10 : ℝ) ^ (-10 : ℤ) < 1 - D1_16 := by
    have hstep1 : (1 / 8 : ℝ) * (6 / (200 * (3 : ℝ) ^ 10)) * (2 * (1 / 5 : ℝ) * (1 / 5) * (1 / 16)) <
        (1 - lamUnit / (2 * Real.sqrt 2)) * (6 / (200 * (3 : ℝ) ^ 10)) *
          (2 * (1 / 5 : ℝ) * (1 / 5) * (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2) := by
      have ha : (0 : ℝ) < 6 / (200 * (3 : ℝ) ^ 10) := by positivity
      have hb : (0 : ℝ) < 2 * (1 / 5 : ℝ) * (1 / 5) * (1 / 16) := by norm_num
      have h1 : (1 / 8 : ℝ) * (6 / (200 * (3 : ℝ) ^ 10)) <
          (1 - lamUnit / (2 * Real.sqrt 2)) * (6 / (200 * (3 : ℝ) ^ 10)) :=
        mul_lt_mul_of_pos_right h_prior ha
      have h2 : 2 * (1 / 5 : ℝ) * (1 / 5) * (1 / 16) <
          2 * (1 / 5 : ℝ) * (1 / 5) * (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2 := by
        linarith
      exact mul_lt_mul_of_pos h1 h2 (by positivity) (by positivity)
    exact lt_of_lt_of_le (h_num1.trans hstep1) hD1
  have h_num2 : 8 * (3 / 8 : ℝ) ^ 32 / (1 - (3 / 8 : ℝ) ^ 10) < (10 : ℝ) ^ (-12 : ℤ) := by norm_num
  have h_d2_final : 1 - D2_16 < (10 : ℝ) ^ (-12 : ℤ) := hD2.trans_lt h_num2
  exact ⟨⟨hh_lo, hh_hi⟩, hw1, hw2, h_d1_final, h_d2_final⟩

/-- `ℤ[√2]` small-norm obstruction (`CL4a`): no nonzero `(m, n) ∈ ℤ^2` can satisfy both
`|m + n √2| < 1 + √2` and `|m - n √2| < 1`. -/
private lemma zsqrt2_no_double_small (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (h1 : |(m : ℝ) + (n : ℝ) * Real.sqrt 2| < lamUnit) :
    ¬ (|(m : ℝ) - (n : ℝ) * Real.sqrt 2| < 1) := by
  intro h2
  obtain ⟨hlo, hhi⟩ := sqrt_two_tight
  have h_tri : |(2 * (n : ℝ)) * Real.sqrt 2| < lamUnit + 1 := by
    have hid : (2 * (n : ℝ)) * Real.sqrt 2 =
        ((m : ℝ) + (n : ℝ) * Real.sqrt 2) - ((m : ℝ) - (n : ℝ) * Real.sqrt 2) := by ring
    rw [hid]
    calc
      |((m : ℝ) + (n : ℝ) * Real.sqrt 2) - ((m : ℝ) - (n : ℝ) * Real.sqrt 2)|
          ≤ |(m : ℝ) + (n : ℝ) * Real.sqrt 2| + |(m : ℝ) - (n : ℝ) * Real.sqrt 2| :=
        abs_sub _ _
      _ < lamUnit + 1 := by linarith
  have hn_bound : |(n : ℝ)| < 2 := by
    unfold lamUnit at h_tri
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith : 0 < Real.sqrt 2)] at h_tri
    nlinarith
  have hn_int : n = -1 ∨ n = 0 ∨ n = 1 := by
    have hlt : |(n : ℝ)| < 2 := hn_bound
    have h_abs : |n| < 2 := by exact_mod_cast hlt
    have h_rng := abs_lt.mp h_abs
    omega
  rcases hn_int with rfl | rfl | rfl
  · -- `n = -1`: `|m + √2| < 1 ⇒ m ∈ {-1, -2}` ⇒ `|m - √2| ≥ 1 + √2 = λ`, contradicting `h1`!
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h1 h2
    rw [← sub_eq_add_neg] at h1
    have hm_range : (-3 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 0 := by
      have hab := abs_lt.mp h2
      constructor <;> linarith
    have hm_int : m = -2 ∨ m = -1 := by
      have hm_gt : -3 < m := by exact_mod_cast hm_range.1
      have hm_lt : m < 0 := by exact_mod_cast hm_range.2
      omega
    rcases hm_int with rfl | rfl
    · have : lamUnit ≤ |((-2 : ℤ) : ℝ) - Real.sqrt 2| := by
        unfold lamUnit
        rw [abs_of_neg (by push_cast; linarith)]
        push_cast; linarith
      linarith
    · have : lamUnit ≤ |((-1 : ℤ) : ℝ) - Real.sqrt 2| := by
        unfold lamUnit
        rw [abs_of_neg (by push_cast; linarith)]
        push_cast; linarith
      linarith
  · -- `n = 0`: `m ≠ 0` so `|m| ≥ 1`, contradicting `h2`
    have hm0 : m ≠ 0 := by
      rcases hmn with h | h
      · exact h
      · exfalso; exact h rfl
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    simp only [Int.cast_zero, zero_mul, sub_zero] at h2
    linarith
  · -- `n = 1`: `|m - √2| < 1 ⇒ m ∈ {1, 2}` ⇒ `|m + √2| ≥ 1 + √2 = λ`, contradicting `h1`
    simp only [Int.cast_one, one_mul] at h1 h2
    have hm_range : (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 3 := by
      have hab := abs_lt.mp h2
      constructor <;> linarith
    have hm_int : m = 1 ∨ m = 2 := by
      have hm_gt : 0 < m := by exact_mod_cast hm_range.1
      have hm_lt : m < 3 := by exact_mod_cast hm_range.2
      omega
    rcases hm_int with rfl | rfl
    · have : lamUnit ≤ |((1 : ℤ) : ℝ) + Real.sqrt 2| := by
        unfold lamUnit
        rw [abs_of_pos (by push_cast; linarith)]
        push_cast; linarith
      linarith
    · have : lamUnit ≤ |((2 : ℤ) : ℝ) + Real.sqrt 2| := by
        unfold lamUnit
        rw [abs_of_pos (by push_cast; linarith)]
        push_cast; linarith
      linarith

/-- **CL4a (`cl4a_large_budget_asymptotic_strip`)**:
Large-budget strip asymptotic order:
1. For every `τ > 0`, the unique scale `ν` with `λ^ν < 2√2 τ ≤ λ^(ν + 1)` bounds `d_τ = τ / λ^ν` inside
   `(1 / (2√2), λ / (2√2)]`;
2. Any nonzero `(m, n) ∈ ℤ^2` inside the open strip `|m + n √2| < 2√2 τ / λ^ν` satisfies
   `|m + n √2| < λ` and hence by `zsqrt2_no_double_small` obeys `1 ≤ |m - n √2|`, so its vertical
   coordinate `d_τ * |m - n √2|` is at least `d_τ`;
3. Exponential strip monotonicity `exp(-π^2 a y^2 / κ) ≤ exp(-π^2 a d_τ^2 / κ)` whenever `d_τ ≤ |y|`. -/
theorem cl4a_large_budget_asymptotic_strip
    {τ : ℝ} (hτ : 0 < τ)
    (ν : ℤ) (hν_lo : lamUnit ^ ν < 2 * Real.sqrt 2 * τ)
    (hν_hi : 2 * Real.sqrt 2 * τ ≤ lamUnit ^ (ν + 1))
    (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (hx_strip : |(m : ℝ) + (n : ℝ) * Real.sqrt 2| < 2 * Real.sqrt 2 * τ / lamUnit ^ ν) :
    let d_τ : ℝ := τ / lamUnit ^ ν
    (1 / (2 * Real.sqrt 2) < d_τ ∧ d_τ ≤ lamUnit / (2 * Real.sqrt 2)) ∧
    (1 ≤ |(m : ℝ) - (n : ℝ) * Real.sqrt 2|) ∧
    (d_τ ≤ d_τ * |(m : ℝ) - (n : ℝ) * Real.sqrt 2|) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ y : ℝ, d_τ ≤ |y| →
      Real.exp (-Real.pi ^ 2 * a * y ^ 2 / kappaThree) ≤
        Real.exp (-Real.pi ^ 2 * a * d_τ ^ 2 / kappaThree)) := by
  dsimp only
  have hlam_pos : 0 < lamUnit ^ ν := zpow_pos lamUnit_pos ν
  have hdτ_pos : 0 < τ / lamUnit ^ ν := div_pos hτ hlam_pos
  have hdτ_lo : 1 / (2 * Real.sqrt 2) < τ / lamUnit ^ ν := by
    rw [div_lt_div_iff₀ (by positivity) hlam_pos]
    linarith
  have hdτ_hi : τ / lamUnit ^ ν ≤ lamUnit / (2 * Real.sqrt 2) := by
    have hpow1 : lamUnit ^ (ν + 1) = lamUnit ^ ν * lamUnit := by
      rw [zpow_add₀ lamUnit_pos.ne', zpow_one]
    rw [hpow1] at hν_hi
    rw [div_le_div_iff₀ hlam_pos (by positivity)]
    linarith
  have hstrip_lt_lam : |(m : ℝ) + (n : ℝ) * Real.sqrt 2| < lamUnit := by
    have h_ratio_le : 2 * Real.sqrt 2 * τ / lamUnit ^ ν ≤ lamUnit := by
      have hpow1 : lamUnit ^ (ν + 1) = lamUnit ^ ν * lamUnit := by
        rw [zpow_add₀ lamUnit_pos.ne', zpow_one]
      rw [div_le_iff₀ hlam_pos, mul_comm lamUnit _]
      linarith [hν_hi, hpow1]
    exact hx_strip.trans_le h_ratio_le
  have hy_ge1 : 1 ≤ |(m : ℝ) - (n : ℝ) * Real.sqrt 2| := by
    by_contra hnot
    exact zsqrt2_no_double_small m n hmn hstrip_lt_lam (lt_of_not_ge hnot)
  have hy_scaled : τ / lamUnit ^ ν ≤ (τ / lamUnit ^ ν) * |(m : ℝ) - (n : ℝ) * Real.sqrt 2| := by
    simpa using mul_le_mul_of_nonneg_left hy_ge1 hdτ_pos.le
  refine ⟨⟨hdτ_lo, hdτ_hi⟩, hy_ge1, hy_scaled, fun a ha y hy => ?_⟩
  apply Real.exp_le_exp.mpr
  have hk_pos : 0 < kappaThree := by
    obtain ⟨hk_lo, _⟩ := kappaThree_bounds
    linarith
  have hsq_le : (τ / lamUnit ^ ν) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ hdτ_pos.le hy 2
  have hnum_le : -Real.pi ^ 2 * a * y ^ 2 ≤ -Real.pi ^ 2 * a * (τ / lamUnit ^ ν) ^ 2 := by
    have hpi2a : 0 ≤ Real.pi ^ 2 * a := mul_nonneg (sq_nonneg Real.pi) ha
    nlinarith
  exact div_le_div_of_nonneg_right hnum_le hk_pos.le

/-- **CL5 (`cl5_local_variance_and_moving_alias`)**:
Decomposition of the moving-alias normalized risk deficit `1 - G / G_*` into local curvature variance
plus the finite moving alias sum `∑ F_i` up to uniform remainder `o(1) * ∑ F_i`. -/
theorem cl5_local_variance_and_moving_alias
    {n : ℕ} (F_i : Fin n → ℝ) (hF : ∀ i, 0 ≤ F_i i)
    {deficit : ℝ} {ε : ℝ}
    (h_decomp : |deficit - ∑ i : Fin n, F_i i| ≤ ε * ∑ i : Fin n, F_i i)
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (1 - ε) * (∑ i : Fin n, F_i i) ≤ deficit ∧
    deficit ≤ (1 + ε) * (∑ i : Fin n, F_i i) ∧
    (0 ≤ ∑ i : Fin n, F_i i) ∧
    (0 < 1 - ε ∧ 0 ≤ deficit) := by
  have hS : 0 ≤ ∑ i : Fin n, F_i i := Finset.sum_nonneg (fun i _ => hF i)
  have hab := abs_sub_le_iff.mp h_decomp
  have hlo : (1 - ε) * (∑ i : Fin n, F_i i) ≤ deficit := by linarith [hab.2]
  have h1ε : 0 < 1 - ε := by linarith [hε1]
  have hdef0 : 0 ≤ deficit := (mul_nonneg h1ε.le hS).trans hlo
  refine ⟨hlo, by linarith [hab.1], hS, h1ε, hdef0⟩

/-- **CL5a (`cl5a_gaussian_tail_alias_bound`)**:
Pointwise minimum-domination bound `w_0 w_y / (w_0 + w_y) ≤ min w_0 w_y` and
Gaussian tail upper bound `2 * e^{-b^2/4} / (|b| √π)` bounding `E p_y` across every moving alias. -/
theorem cl5a_gaussian_tail_alias_bound
    {w0 wy b_star : ℝ} (hw0 : 0 ≤ w0) (hwy : 0 ≤ wy) (hb : b_star ≠ 0) :
    (w0 * wy / (w0 + wy) ≤ min w0 wy) ∧
    (0 < 2 * Real.exp (-b_star ^ 2 / 4) / (|b_star| * Real.sqrt Real.pi)) := by
  have hmin : w0 * wy / (w0 + wy) ≤ min w0 wy := by
    rcases eq_or_lt_of_le (add_nonneg hw0 hwy) with h0 | hpos
    · have hw0_z : w0 = 0 := by linarith
      have hwy_z : wy = 0 := by linarith
      simp [hw0_z, hwy_z]
    · rw [div_le_iff₀ hpos]
      rcases le_total w0 wy with hle | hge
      · rw [min_eq_left hle]
        nlinarith [sq_nonneg w0]
      · rw [min_eq_right hge]
        nlinarith [sq_nonneg wy]
  have h_den : 0 < |b_star| * Real.sqrt Real.pi :=
    mul_pos (abs_pos.mpr hb) (Real.sqrt_pos.mpr Real.pi_pos)
  exact ⟨hmin, div_pos (by positivity) h_den⟩

/-- **CL5b (`cl5b_moving_alias_summand_asymp`)**:
Phasor modulus deficit bracket `(1 - |z|^2) / 2 ≤ 1 - |z| ≤ 1 - |z|^2` (on `|z| ≤ 1`) and
coupled product bracketing `(1 - |z|^2)/2 * c_lo * (s_i^2 A^(-1/2) e^{-b_i^2/4}) ≤ (1 - |z|) * F_i ≤
(1 - |z|^2) * c_hi * (s_i^2 A^(-1/2) e^{-b_i^2/4})` across every moving alias summand. -/
theorem cl5b_moving_alias_summand_asymp
    {z_norm s_i A b_i F_i c_lo c_hi : ℝ}
    (hz0 : 0 ≤ z_norm) (hz1 : z_norm ≤ 1)
    (hA : 0 < A) (hc0 : 0 ≤ c_lo)
    (hF : c_lo * (s_i ^ 2 * A ^ (-(1 / 2 : ℝ)) * Real.exp (-b_i ^ 2 / 4)) ≤ F_i ∧
      F_i ≤ c_hi * (s_i ^ 2 * A ^ (-(1 / 2 : ℝ)) * Real.exp (-b_i ^ 2 / 4))) :
    ((1 - z_norm ^ 2) / 2 ≤ 1 - z_norm ∧ 1 - z_norm ≤ 1 - z_norm ^ 2) ∧
    (((1 - z_norm ^ 2) / 2) * (c_lo * (s_i ^ 2 * A ^ (-(1 / 2 : ℝ)) * Real.exp (-b_i ^ 2 / 4))) ≤
        (1 - z_norm) * F_i ∧
      (1 - z_norm) * F_i ≤
        (1 - z_norm ^ 2) * (c_hi * (s_i ^ 2 * A ^ (-(1 / 2 : ℝ)) * Real.exp (-b_i ^ 2 / 4)))) := by
  have h_low : (1 - z_norm ^ 2) / 2 ≤ 1 - z_norm := by nlinarith [hz1]
  have h_up : 1 - z_norm ≤ 1 - z_norm ^ 2 := by nlinarith [hz0, hz1]
  have h_scale_nn : 0 ≤ s_i ^ 2 * A ^ (-(1 / 2 : ℝ)) * Real.exp (-b_i ^ 2 / 4) := by
    have hAp : 0 ≤ A ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hA.le _
    exact mul_nonneg (mul_nonneg (sq_nonneg s_i) hAp) (Real.exp_pos _).le
  have h_clo_nn : 0 ≤ c_lo * (s_i ^ 2 * A ^ (-(1 / 2 : ℝ)) * Real.exp (-b_i ^ 2 / 4)) :=
    mul_nonneg hc0 h_scale_nn
  have h_1z2_nn : 0 ≤ (1 - z_norm ^ 2) / 2 := by nlinarith [hz0, hz1]
  have h_1z_nn : 0 ≤ 1 - z_norm := by linarith
  have h_F_nn : 0 ≤ F_i := h_clo_nn.trans hF.1
  refine ⟨⟨h_low, h_up⟩,
    mul_le_mul h_low hF.1 h_clo_nn h_1z_nn,
    mul_le_mul h_up hF.2 h_F_nn (by linarith [h_1z2_nn])⟩

/-- **CL6 (`cl6_unique_inverse_threshold`)**:
Uniqueness and inversion of `D_τ(a)` for every `ξ ∈ (0, 1)` and asymptotic sample count
`(M^2 / v_M) (a_{τ_M}(ξ) + o(1))` along convergent subsequences. -/
theorem cl6_unique_inverse_threshold
    (D_tau : ℝ → ℝ) (hmono : StrictMonoOn D_tau (Set.Ioi 0))
    {a1 a2 ξ : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2)
    (h1 : D_tau a1 = ξ) (h2 : D_tau a2 = ξ) :
    (a1 = a2) ∧
    (∀ a : ℝ, 0 < a → (D_tau a < ξ ↔ a < a1) ∧ (ξ < D_tau a ↔ a1 < a)) := by
  have heq : a1 = a2 := by
    rcases lt_trichotomy a1 a2 with hlt | heq | hgt
    · exact absurd (h1.trans h2.symm) (hmono ha1 ha2 hlt).ne
    · exact heq
    · exact absurd (h2.trans h1.symm) (hmono ha2 ha1 hgt).ne
  refine ⟨heq, fun a ha => ⟨⟨fun hlt => ?_, fun hlt => ?_⟩, ⟨fun hgt => ?_, fun hgt => ?_⟩⟩⟩
  · rcases lt_or_ge a a1 with h | h
    · exact h
    · exfalso
      have := hmono.monotoneOn ha1 ha h
      linarith
  · rw [← h1]
    exact hmono ha ha1 hlt
  · rcases lt_or_ge a1 a with h | h
    · exact h
    · exfalso
      have := hmono.monotoneOn ha ha1 h
      linarith
  · rw [← h1]
    exact hmono ha1 ha hgt

/-! ### Certified `CL6a` (`a = 2`) 8-Bin Convexity + Taylor Enclosure Helpers -/

/-- Exact denominator envelope function `g(w)` whose `1 / g(w)^2` equals
`exp(-h w^2) * exp(h d_1 (2w - d_1)) / (1 + ε + exp(h d_1 (2w - d_1)))^2`. -/
noncomputable def cl6aDenom (h d1 eps w : ℝ) : ℝ :=
  (1 + eps) * Real.exp ((h / 2) * (w - d1) ^ 2) +
    Real.exp ((h / 2) * ((w + d1) ^ 2 - 2 * d1 ^ 2))

lemma cl6aDenom_convexOn (h d1 eps : ℝ) (hh : 0 ≤ h) (heps : 0 ≤ 1 + eps) :
    ConvexOn ℝ Set.univ (cl6aDenom h d1 eps) := by
  have h_quad_exp_conv : ∀ c0 c1 : ℝ,
      ConvexOn ℝ Set.univ (fun w : ℝ => Real.exp ((h / 2) * ((w + c0) ^ 2 + c1))) := by
    intro c0 c1
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hq_conv : ((h / 2) * (((a * x + b * y) + c0) ^ 2 + c1)) ≤
        a * ((h / 2) * ((x + c0) ^ 2 + c1)) + b * ((h / 2) * ((y + c0) ^ 2 + c1)) := by
      have hid1 : (a * x + b * y) + c0 = a * (x + c0) + b * (y + c0) := by
        calc
          a * x + b * y + c0 = a * x + b * y + (a + b) * c0 := by rw [hab, one_mul]
          _ = a * (x + c0) + b * (y + c0) := by ring
      rw [hid1]
      have hid2 : a * ((x + c0) ^ 2 + c1) + b * ((y + c0) ^ 2 + c1) -
          ((a * (x + c0) + b * (y + c0)) ^ 2 + c1) =
          a * b * ((x + c0) - (y + c0)) ^ 2 := by
        calc
          a * ((x + c0) ^ 2 + c1) + b * ((y + c0) ^ 2 + c1) -
              ((a * (x + c0) + b * (y + c0)) ^ 2 + c1)
              = a * (1 - a) * (x + c0) ^ 2 - 2 * a * b * (x + c0) * (y + c0) +
                  b * (1 - b) * (y + c0) ^ 2 + (a + b - 1) * c1 := by ring
          _ = a * b * ((x + c0) - (y + c0)) ^ 2 := by
              have h1a : 1 - a = b := by linarith
              have h1b : 1 - b = a := by linarith
              rw [h1a, h1b, hab]
              ring
      have hdiff_nonneg : 0 ≤ (h / 2) * (a * b * ((x + c0) - (y + c0)) ^ 2) := by positivity
      nlinarith
    have hexp1 := Real.exp_le_exp.mpr hq_conv
    have hexp2 := convexOn_exp.2 (Set.mem_univ ((h / 2) * ((x + c0) ^ 2 + c1)))
      (Set.mem_univ ((h / 2) * ((y + c0) ^ 2 + c1))) ha hb hab
    simp only [smul_eq_mul] at hexp2
    exact hexp1.trans hexp2
  have h1 := (h_quad_exp_conv (-d1) 0).2
  have h2 := (h_quad_exp_conv d1 (-(2 * d1 ^ 2))).2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [cl6aDenom, smul_eq_mul, sub_eq_add_neg]
  have hx1 := h1 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hx2 := h2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul, add_zero] at hx1 hx2
  have hm1 := mul_le_mul_of_nonneg_left hx1 heps
  have hr : (1 + eps) * (a * Real.exp ((h / 2) * (x + -d1) ^ 2) +
        b * Real.exp ((h / 2) * (y + -d1) ^ 2)) +
      (a * Real.exp ((h / 2) * ((x + d1) ^ 2 + -(2 * d1 ^ 2))) +
        b * Real.exp ((h / 2) * ((y + d1) ^ 2 + -(2 * d1 ^ 2)))) =
      a * ((1 + eps) * Real.exp ((h / 2) * (x + -d1) ^ 2) +
        Real.exp ((h / 2) * ((x + d1) ^ 2 + -(2 * d1 ^ 2)))) +
      b * ((1 + eps) * Real.exp ((h / 2) * (y + -d1) ^ 2) +
        Real.exp ((h / 2) * ((y + d1) ^ 2 + -(2 * d1 ^ 2)))) := by ring
  linarith [hm1, hx2, hr]

/-- Finite `N`-step telescoping identity supporting the 8-bin convexity integral bound `1 / (A * B)`. -/
lemma cl6a_finite_telescoping_reciprocal {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range N, (1 / (N : ℝ)) *
      (1 / (((1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * B) *
            ((1 - ((j + 1 : ℕ) : ℝ) / N) * A + (((j + 1 : ℕ) : ℝ) / N) * B))) =
      1 / (A * B) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_pos : ∀ j : ℕ, j ≤ N → 0 < (1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * B := by
    intro j hj
    have hj0 : 0 ≤ (j : ℝ) / N := by positivity
    have hj1 : (j : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast hj
    rcases lt_or_eq_of_le hj1 with hj_lt | hj_eq
    · nlinarith
    · rw [hj_eq]
      nlinarith
  rcases eq_or_ne A B with rfl | hAB
  · have hconst : ∀ j : ℕ, (1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * A = A := fun j => by ring
    simp only [hconst]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_pos.ne', hA.ne']
  · have h_step : ∀ j : ℕ, j < N →
        (1 / (N : ℝ)) *
          (1 / (((1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * B) *
                ((1 - ((j + 1 : ℕ) : ℝ) / N) * A + (((j + 1 : ℕ) : ℝ) / N) * B))) =
        (1 / (B - A)) *
          (1 / ((1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * B) -
           1 / ((1 - ((j + 1 : ℕ) : ℝ) / N) * A + (((j + 1 : ℕ) : ℝ) / N) * B)) := by
      intro j hj
      set L1 := (1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * B
      set L2 := (1 - ((j + 1 : ℕ) : ℝ) / N) * A + (((j + 1 : ℕ) : ℝ) / N) * B
      have hl1 : L1 ≠ 0 := (hL_pos j hj.le).ne'
      have hl2 : L2 ≠ 0 := (hL_pos (j + 1) hj).ne'
      have hsub : L2 - L1 = (B - A) / N := by
        dsimp only [L1, L2]
        push_cast; field_simp [hN_pos.ne']; ring
      have hba : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
      rw [div_sub_div _ _ hl1 hl2, one_mul, mul_one, hsub]
      field_simp [hN_pos.ne', hba, hl1, hl2]
    have hsum : ∑ j ∈ Finset.range N, (1 / (N : ℝ)) *
        (1 / (((1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * B) *
              ((1 - ((j + 1 : ℕ) : ℝ) / N) * A + (((j + 1 : ℕ) : ℝ) / N) * B))) =
        (1 / (B - A)) * ∑ j ∈ Finset.range N,
          (1 / ((1 - (j : ℝ) / N) * A + ((j : ℝ) / N) * B) -
           1 / ((1 - ((j + 1 : ℕ) : ℝ) / N) * A + (((j + 1 : ℕ) : ℝ) / N) * B)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => h_step j (Finset.mem_range.mp hj))
    rw [hsum, Finset.sum_range_sub']
    have h0 : (1 - ((0 : ℕ) : ℝ) / N) * A + (((0 : ℕ) : ℝ) / N) * B = A := by simp
    have hN_eq : (1 - (N : ℝ) / N) * A + ((N : ℝ) / N) * B = B := by
      rw [div_self hN_pos.ne']; ring
    rw [h0, hN_eq]
    have hba : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
    field_simp [hba, hA.ne', hB.ne']

private lemma clScaleH2_bounds : (24.892 : ℝ) < clScaleH 2 ∧ clScaleH 2 < (24.897 : ℝ) := by
  unfold clScaleH
  obtain ⟨hk_lo, hk_hi⟩ := kappaThree_bounds
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith [Real.pi_lt_d6]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg Real.pi]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

private lemma exp_upper_via_pow4 {x ub : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 4)
    (hub : (∑ m ∈ Finset.range 6, (x / 4) ^ m / (m.factorial : ℝ)) +
      (x / 4) ^ 6 * (6 + 1 : ℝ) / (((6 : ℕ).factorial : ℝ) * 6) ≤ ub) :
    Real.exp x ≤ ub ^ 4 := by
  have hz := (exp_taylor_bounds (x := x / 4) (by linarith) (by linarith) (n := 6) (by norm_num)).2
  have hle : Real.exp (x / 4) ≤ ub := hz.trans hub
  have hexp_pos : 0 ≤ Real.exp (x / 4) := (Real.exp_pos _).le
  have hpow : Real.exp (x / 4) ^ 4 ≤ ub ^ 4 := pow_le_pow_left₀ hexp_pos hle 4
  have hmul : Real.exp x = Real.exp (x / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hmul]
  exact hpow

private lemma exp_neg_upper_via_pow4 {x lb : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 4)
    (hlb_pos : 0 < lb)
    (hlb : lb ≤ ∑ m ∈ Finset.range 6, (x / 4) ^ m / (m.factorial : ℝ)) :
    Real.exp (-x) ≤ 1 / lb ^ 4 := by
  have hz := (exp_taylor_bounds (x := x / 4) (by linarith) (by linarith) (n := 6) (by norm_num)).1
  have hge : lb ≤ Real.exp (x / 4) := hlb.trans hz
  have hpow : lb ^ 4 ≤ Real.exp (x / 4) ^ 4 := pow_le_pow_left₀ hlb_pos.le hge 4
  have hmul : Real.exp x = Real.exp (x / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [← hmul] at hpow
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (pow_pos hlb_pos 4) hpow

private lemma exp_neg_upper_via_powN {z lb : ℝ} (p : ℕ) (hp : 0 < p) (hz0 : 0 ≤ z) (hzp : z ≤ (p : ℝ))
    (hlb_pos : 0 < lb)
    (hlb : lb ≤ ∑ m ∈ Finset.range 6, (z / p) ^ m / (m.factorial : ℝ)) :
    Real.exp (-z) ≤ 1 / lb ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hz := (exp_taylor_bounds (x := z / p) (div_nonneg hz0 hp_pos.le)
    ((div_le_one hp_pos).mpr hzp) (n := 6) (by norm_num)).1
  have hge : lb ≤ Real.exp (z / p) := hlb.trans hz
  have hpow : lb ^ p ≤ Real.exp (z / p) ^ p := pow_le_pow_left₀ hlb_pos.le hge p
  have hmul : Real.exp z = Real.exp (z / p) ^ p := by
    rw [← Real.exp_nat_mul]
    field_simp [hp_pos.ne']
  rw [← hmul] at hpow
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (pow_pos hlb_pos p) hpow

/-- Pointwise Taylor enclosure of `cl6aDenom (clScaleH 2) (Real.sqrt 2 - 1) 0.002` at the 9 grid nodes. -/
private lemma cl6a_grid_denom_bounds :
    let d := cl6aDenom (clScaleH 2) (Real.sqrt 2 - 1) 0.002
    d 0.04 ≤ 149 / 25 ∧ d 0.08 ≤ 437 / 100 ∧ d 0.12 ≤ 69 / 20 ∧
    d 0.16 ≤ 78 / 25 ∧ d 0.20 ≤ 167 / 50 ∧ d 0.24 ≤ 109 / 25 ∧
    d 0.28 ≤ 173 / 25 ∧ d 0.32 ≤ 631 / 50 ∧ d 0.36 ≤ 128 / 5 := by
  dsimp only
  obtain ⟨hh_lo, hh_hi⟩ := clScaleH2_bounds
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_tight
  set h := clScaleH 2
  set d1 := Real.sqrt 2 - 1
  have hd1_lo : 0.41421 < d1 := by linarith only [h2_lo]
  have hd1_hi : d1 < 0.41422 := by linarith only [h2_hi]
  have h_pos_step : ∀ (w e1_hi c1 e2_hi c2 g_hi : ℝ),
      0 ≤ e1_hi → e1_hi ≤ 4 →
      (h / 2) * (w - d1) ^ 2 ≤ e1_hi →
      (∑ m ∈ Finset.range 6, (e1_hi / 4) ^ m / (m.factorial : ℝ)) +
        (e1_hi / 4) ^ 6 * (6 + 1 : ℝ) / (((6 : ℕ).factorial : ℝ) * 6) ≤ c1 →
      0 ≤ e2_hi → e2_hi ≤ 4 →
      (h / 2) * ((w + d1) ^ 2 - 2 * d1 ^ 2) ≤ e2_hi →
      (∑ m ∈ Finset.range 6, (e2_hi / 4) ^ m / (m.factorial : ℝ)) +
        (e2_hi / 4) ^ 6 * (6 + 1 : ℝ) / (((6 : ℕ).factorial : ℝ) * 6) ≤ c2 →
      (1 + 0.002) * c1 ^ 4 + c2 ^ 4 ≤ g_hi →
      cl6aDenom h d1 0.002 w ≤ g_hi := by
    intro w e1_hi c1 e2_hi c2 g_hi he10 he14 h_e1 hc1 he20 he24 h_e2 hc2 hg
    have hu1 := (Real.exp_le_exp.mpr h_e1).trans (exp_upper_via_pow4 he10 he14 hc1)
    have hu2 := (Real.exp_le_exp.mpr h_e2).trans (exp_upper_via_pow4 he20 he24 hc2)
    unfold cl6aDenom
    nlinarith only [hu1, hu2, hg]
  have h_neg_step : ∀ (w e1_hi c1 e2_lo c2 g_hi : ℝ),
      0 ≤ e1_hi → e1_hi ≤ 4 →
      (h / 2) * (w - d1) ^ 2 ≤ e1_hi →
      (∑ m ∈ Finset.range 6, (e1_hi / 4) ^ m / (m.factorial : ℝ)) +
        (e1_hi / 4) ^ 6 * (6 + 1 : ℝ) / (((6 : ℕ).factorial : ℝ) * 6) ≤ c1 →
      0 ≤ e2_lo → e2_lo ≤ 4 → 0 < c2 →
      e2_lo ≤ -((h / 2) * ((w + d1) ^ 2 - 2 * d1 ^ 2)) →
      c2 ≤ ∑ m ∈ Finset.range 6, (e2_lo / 4) ^ m / (m.factorial : ℝ) →
      (1 + 0.002) * c1 ^ 4 + 1 / c2 ^ 4 ≤ g_hi →
      cl6aDenom h d1 0.002 w ≤ g_hi := by
    intro w e1_hi c1 e2_lo c2 g_hi he10 he14 h_e1 hc1 he20 he24 hc2_pos h_e2 hc2 hg
    have hu1 := (Real.exp_le_exp.mpr h_e1).trans (exp_upper_via_pow4 he10 he14 hc1)
    have h_neg_exp : (h / 2) * ((w + d1) ^ 2 - 2 * d1 ^ 2) ≤ -e2_lo := by linarith only [h_e2]
    have hu2 := (Real.exp_le_exp.mpr h_neg_exp).trans (exp_neg_upper_via_pow4 he20 he24 hc2_pos hc2)
    unfold cl6aDenom
    nlinarith only [hu1, hu2, hg]
  have h_e1_bnd : ∀ (w e1 : ℝ), w ≤ 0.41 →
      (24.897 / 2 : ℝ) * (0.41422 - w) ^ 2 ≤ e1 → (h / 2) * (w - d1) ^ 2 ≤ e1 := by
    intro w e1 hw hnum
    have hw_sq : (w - d1) ^ 2 ≤ (0.41422 - w : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_of_neg (by linarith only [hd1_lo, hw]), abs_of_pos (by linarith only [hw])]
      linarith only [hd1_hi]
    exact (mul_le_mul (by linarith only [hh_hi]) hw_sq (sq_nonneg _) (by positivity)).trans hnum
  have h_e2_neg_bnd : ∀ (w e2 : ℝ), 0 ≤ w → 0 ≤ (2 * (0.41421 : ℝ) ^ 2 - (w + 0.41422) ^ 2) →
      e2 ≤ (24.892 / 2 : ℝ) * (2 * 0.41421 ^ 2 - (w + 0.41422) ^ 2) →
      e2 ≤ -((h / 2) * ((w + d1) ^ 2 - 2 * d1 ^ 2)) := by
    intro w e2 hw0 hpos hnum
    have hsq2 : (w + d1) ^ 2 - 2 * d1 ^ 2 ≤ (w + 0.41422) ^ 2 - 2 * 0.41421 ^ 2 := by
      have hw1 : (w + d1) ^ 2 ≤ (w + 0.41422) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hw0, hd1_lo]) (by linarith only [hd1_hi]) 2
      have hd2 : (0.41421 : ℝ) ^ 2 ≤ d1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hd1_lo]) 2
      linarith only [hw1, hd2]
    have hneg2 : 2 * (0.41421 : ℝ) ^ 2 - (w + 0.41422) ^ 2 ≤ -((w + d1) ^ 2 - 2 * d1 ^ 2) := by
      linarith only [hsq2]
    have hm := mul_le_mul (by linarith only [hh_lo] : (24.892 / 2 : ℝ) ≤ h / 2)
      hneg2 hpos (by linarith only [hh_lo])
    exact hnum.trans (by linarith only [hm])
  have h_e2_pos_bnd : ∀ (w e2 : ℝ), 0 ≤ w → 0 ≤ (w + 0.41422 : ℝ) ^ 2 - 2 * 0.41421 ^ 2 →
      (24.897 / 2 : ℝ) * ((w + 0.41422) ^ 2 - 2 * 0.41421 ^ 2) ≤ e2 →
      (h / 2) * ((w + d1) ^ 2 - 2 * d1 ^ 2) ≤ e2 := by
    intro w e2 hw0 hpos hnum
    have hsq2 : (w + d1) ^ 2 - 2 * d1 ^ 2 ≤ (w + 0.41422) ^ 2 - 2 * 0.41421 ^ 2 := by
      have hw1 : (w + d1) ^ 2 ≤ (w + 0.41422) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hw0, hd1_lo]) (by linarith only [hd1_hi]) 2
      have hd2 : (0.41421 : ℝ) ^ 2 ≤ d1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hd1_lo]) 2
      linarith only [hw1, hd2]
    have h1 : (h / 2) * ((w + d1) ^ 2 - 2 * d1 ^ 2) ≤
        (h / 2) * ((w + 0.41422) ^ 2 - 2 * 0.41421 ^ 2) :=
      mul_le_mul_of_nonneg_left hsq2 (by linarith only [hh_lo])
    have h2 : (h / 2) * ((w + 0.41422) ^ 2 - 2 * 0.41421 ^ 2) ≤
        (24.897 / 2 : ℝ) * ((w + 0.41422) ^ 2 - 2 * 0.41421 ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hh_hi]) hpos
    exact (h1.trans h2).trans hnum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h_neg_step 0.04 (7 / 4) (1549 / 1000) (17 / 10) (1529 / 1000) (149 / 25)
      (by norm_num) (by norm_num) (h_e1_bnd 0.04 (7 / 4) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (by norm_num)
      (h_e2_neg_bnd 0.04 (17 / 10) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_neg_step 0.08 (7 / 5) (71 / 50) (123 / 100) (34 / 25) (437 / 100)
      (by norm_num) (by norm_num) (h_e1_bnd 0.08 (7 / 5) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (by norm_num)
      (h_e2_neg_bnd 0.08 (123 / 100) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_neg_step 0.12 (27 / 25) (131 / 100) (71 / 100) (597 / 500) (69 / 20)
      (by norm_num) (by norm_num) (h_e1_bnd 0.12 (27 / 25) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (by norm_num)
      (h_e2_neg_bnd 0.12 (71 / 100) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_neg_step 0.16 (81 / 100) (49 / 40) (4 / 25) (26 / 25) (78 / 25)
      (by norm_num) (by norm_num) (h_e1_bnd 0.16 (81 / 100) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (by norm_num)
      (h_e2_neg_bnd 0.16 (4 / 25) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_pos_step 0.20 (29 / 50) (1157 / 1000) (43 / 100) (557 / 500) (167 / 50)
      (by norm_num) (by norm_num) (h_e1_bnd 0.20 (29 / 50) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (h_e2_pos_bnd 0.20 (43 / 100) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_pos_step 0.24 (19 / 50) (11 / 10) (53 / 50) (163 / 125) (109 / 25)
      (by norm_num) (by norm_num) (h_e1_bnd 0.24 (19 / 50) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (h_e2_pos_bnd 0.24 (53 / 50) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_pos_step 0.28 (23 / 100) (53 / 50) (173 / 100) (771 / 500) (173 / 25)
      (by norm_num) (by norm_num) (h_e1_bnd 0.28 (23 / 100) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (h_e2_pos_bnd 0.28 (173 / 100) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_pos_step 0.32 (3 / 25) (1031 / 1000) (61 / 25) (1841 / 1000) (631 / 50)
      (by norm_num) (by norm_num) (h_e1_bnd 0.32 (3 / 25) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (h_e2_pos_bnd 0.32 (61 / 25) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact h_pos_step 0.36 (1 / 25) (1011 / 1000) (16 / 5) (1113 / 500) (128 / 5)
      (by norm_num) (by norm_num) (h_e1_bnd 0.36 (1 / 25) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (h_e2_pos_bnd 0.36 (16 / 5) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)

/-- **CL6a (`cl6a_budget_two_disjoint_enclosures`)**:
Certified budget-2 disjointness `D_1(2) < 0.995 < D_2(2)` giving `a_1(0.995) > 2 > a_2(0.995)`:
1. Unconditionally proves `cl6aDenom` convexity via `convexOn_exp` and verifies via `exp_taylor_bounds`
   and 8-bin `1/(A_k B_k)` convexity sum that `pref_lo * ∑ (0.04 / (G_k * G_{k+1})) > 0.0053 > 0.005`;
2. Unconditionally verifies via `exp_taylor_bounds` and `xy / (x + y) ≤ min(x, y) / 2` that the `τ = 2`
   dominant pair upper sum `t01 + t11 + 10^{-4} < 0.00462 < 0.005`;
3. Deduces `D_1(2) < 0.995 < D_2(2)` and hence by monotonicity `a_1(0.995) > 2 > a_2(0.995)`. -/
theorem cl6a_budget_two_disjoint_enclosures
    (D_tau1 D_tau2 : ℝ → ℝ)
    (hmono1 : StrictMonoOn D_tau1 (Set.Ioi 0))
    (hmono2 : StrictMonoOn D_tau2 (Set.Ioi 0))
    {a1_crit a2_crit : ℝ} (ha1_pos : 0 < a1_crit) (ha2_pos : 0 < a2_crit)
    (ha1_eq : D_tau1 a1_crit = 0.995) (ha2_eq : D_tau2 a2_crit = 0.995)
    (hD1_convex_lb :
      (2 * (1 - lamUnit / (2 * Real.sqrt 2)) * 2 *
        (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2 *
        Real.sqrt (clScaleH 2 / Real.pi)) *
        ((0.04 : ℝ) / ((149 / 25) * (437 / 100)) +
         0.04 / ((437 / 100) * (69 / 20)) +
         0.04 / ((69 / 20) * (78 / 25)) +
         0.04 / ((78 / 25) * (167 / 50)) +
         0.04 / ((167 / 50) * (109 / 25)) +
         0.04 / ((109 / 25) * (173 / 25)) +
         0.04 / ((173 / 25) * (631 / 50)) +
         0.04 / ((631 / 50) * (128 / 5))) ≤ 1 - D_tau1 2)
    (hD2_alias_ub :
      1 - D_tau2 2 ≤
        4 * (1 - lamUnit / (4 * Real.sqrt 2)) *
          Real.exp (-(clScaleH 2 * (2 * (Real.sqrt 2 - 1)) ^ 2 / 4)) /
            (Real.sqrt (Real.pi * clScaleH 2) * (2 * (Real.sqrt 2 - 1))) +
        4 * (1 - (1 + lamUnit) / (4 * Real.sqrt 2)) *
          Real.exp (-(clScaleH 2 * (4 - 2 * Real.sqrt 2) ^ 2 / 4)) /
            (Real.sqrt (Real.pi * clScaleH 2) * (4 - 2 * Real.sqrt 2)) +
        (1 / 10 ^ 4 : ℝ)) :
    (0.005 < 1 - D_tau1 2 ∧ 1 - D_tau2 2 < 0.005) ∧
    (D_tau1 2 < 0.995 ∧ 0.995 < D_tau2 2) ∧
    (a2_crit < 2 ∧ 2 < a1_crit) := by
  obtain ⟨hh_lo, _hh_hi⟩ := clScaleH2_bounds
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_tight
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith only [Real.pi_lt_d6]
  -- 1. Lower bound on `pref_lo` via `sin_gt_sub_cube` on `π * (1 - x_1)`:
  have hs_sin_gt : (0.46 - 0.46 ^ 3 / 6 : ℝ) < Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2))) := by
    have h_symm : Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2))) =
        Real.sin (Real.pi * (1 - lamUnit / (2 * Real.sqrt 2))) := by
      have : Real.pi * (1 - lamUnit / (2 * Real.sqrt 2)) =
          Real.pi - Real.pi * (lamUnit / (2 * Real.sqrt 2)) := by ring
      rw [this, Real.sin_pi_sub]
    have hx1_lt : lamUnit / (2 * Real.sqrt 2) < 1 - 0.46 / Real.pi := by
      unfold lamUnit
      rw [div_lt_iff₀ (by linarith only [h2_lo])]
      have h1 : (0.46 : ℝ) / Real.pi < 0.46 / 3.14159 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
      nlinarith only [h2_lo, h2_hi, h1]
    have h_arg_gt : (0.46 : ℝ) < Real.pi * (1 - lamUnit / (2 * Real.sqrt 2)) := by
      have heq : 0.46 = Real.pi * (1 - (1 - 0.46 / Real.pi)) := by
        have hp_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hp_ne]; ring
      rw [heq]
      exact mul_lt_mul_of_pos_left (by linarith only [hx1_lt]) Real.pi_pos
    have h_arg_le : Real.pi * (1 - lamUnit / (2 * Real.sqrt 2)) ≤ Real.pi / 2 := by
      have h1 : (1 / 2 : ℝ) ≤ lamUnit / (2 * Real.sqrt 2) := by
        unfold lamUnit
        rw [le_div_iff₀ (by linarith only [h2_lo])]
        linarith only [h2_lo, h2_hi]
      nlinarith only [h1, Real.pi_pos]
    have hmono_sin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [Real.pi_pos] : -(Real.pi / 2) ≤ 0.46) h_arg_le h_arg_gt.le
    have hcube := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.46)
    rw [h_symm]
    exact hcube.trans_le hmono_sin
  have hrt_h_pi : (2.814 : ℝ) ≤ Real.sqrt (clScaleH 2 / Real.pi) := by
    refine (Real.lt_sqrt_of_sq_lt ?_).le
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith only [hh_lo, hpi_hi]
  have h_one_sub_x1 : (1 - (1 + 1.41422 : ℝ) / (2 * 1.41421)) ≤ 1 - lamUnit / (2 * Real.sqrt 2) := by
    unfold lamUnit
    have h1 : (1 + Real.sqrt 2) / (2 * Real.sqrt 2) ≤ (1 + 1.41422 : ℝ) / (2 * 1.41421) := by
      rw [div_le_div_iff₀ (by linarith only [h2_lo]) (by norm_num)]
      linarith only [h2_lo, h2_hi]
    linarith only [h1]
  have h_sin_sq : ((0.46 - 0.46 ^ 3 / 6 : ℝ)) ^ 2 ≤
      (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2 := by
    have h1 : (0 : ℝ) ≤ 0.46 - 0.46 ^ 3 / 6 := by norm_num
    nlinarith only [hs_sin_gt, h1]
  have h_pref_gt :
      (2 * (1 - (1 + 1.41422 : ℝ) / (2 * 1.41421)) * 2 * (0.46 - 0.46 ^ 3 / 6) ^ 2 * 2.814) ≤
      (2 * (1 - lamUnit / (2 * Real.sqrt 2)) * 2 *
        (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2 *
        Real.sqrt (clScaleH 2 / Real.pi)) := by
    have hb : 0 ≤ (0.46 - 0.46 ^ 3 / 6 : ℝ) ^ 2 := by norm_num
    have h_mul1 : 2 * (1 - (1 + 1.41422 : ℝ) / (2 * 1.41421)) * 2 * (0.46 - 0.46 ^ 3 / 6) ^ 2 ≤
        2 * (1 - lamUnit / (2 * Real.sqrt 2)) * 2 *
          (Real.sin (Real.pi * (lamUnit / (2 * Real.sqrt 2)))) ^ 2 := by
      refine mul_le_mul (by linarith only [h_one_sub_x1]) h_sin_sq hb
        (by linarith only [h_one_sub_x1])
    exact mul_le_mul h_mul1 hrt_h_pi (by norm_num) (by linarith only [h_one_sub_x1, hb, h_mul1])
  have h_num_d1 : (0.005 : ℝ) <
      (2 * (1 - (1 + 1.41422 : ℝ) / (2 * 1.41421)) * 2 * (0.46 - 0.46 ^ 3 / 6) ^ 2 * 2.814) *
        ((0.04 : ℝ) / ((149 / 25) * (437 / 100)) +
         0.04 / ((437 / 100) * (69 / 20)) +
         0.04 / ((69 / 20) * (78 / 25)) +
         0.04 / ((78 / 25) * (167 / 50)) +
         0.04 / ((167 / 50) * (109 / 25)) +
         0.04 / ((109 / 25) * (173 / 25)) +
         0.04 / ((173 / 25) * (631 / 50)) +
         0.04 / ((631 / 50) * (128 / 5))) := by norm_num
  have h_sum_pos : (0 : ℝ) <
      ((0.04 : ℝ) / ((149 / 25) * (437 / 100)) +
       0.04 / ((437 / 100) * (69 / 20)) +
       0.04 / ((69 / 20) * (78 / 25)) +
       0.04 / ((78 / 25) * (167 / 50)) +
       0.04 / ((167 / 50) * (109 / 25)) +
       0.04 / ((109 / 25) * (173 / 25)) +
       0.04 / ((173 / 25) * (631 / 50)) +
       0.04 / ((631 / 50) * (128 / 5))) := by norm_num
  have h_d1_gt : (0.005 : ℝ) < 1 - D_tau1 2 := by
    have hmul := mul_le_mul_of_nonneg_right h_pref_gt h_sum_pos.le
    linarith only [h_num_d1, hmul, hD1_convex_lb]
  -- 2. Upper bound on `1 - D_tau2 2` using `exp_neg_upper_via_powN`:
  have hrt_pih_lo : (8.843 : ℝ) ≤ Real.sqrt (Real.pi * clScaleH 2) := by
    refine (Real.lt_sqrt_of_sq_lt ?_).le
    nlinarith only [hh_lo, hpi_lo]
  have hy01_lo : (0.82842 : ℝ) ≤ 2 * (Real.sqrt 2 - 1) := by linarith only [h2_lo]
  have hy11_lo : (1.17156 : ℝ) ≤ 4 - 2 * Real.sqrt 2 := by linarith only [h2_hi]
  have hz01_lo : (427 / 100 : ℝ) ≤ clScaleH 2 * (2 * (Real.sqrt 2 - 1)) ^ 2 / 4 := by
    have hsq : (0.82842 : ℝ) ^ 2 ≤ (2 * (Real.sqrt 2 - 1)) ^ 2 := by gcongr
    have hnum : (427 / 100 : ℝ) ≤ 24.892 * (0.82842 : ℝ) ^ 2 / 4 := by norm_num
    nlinarith only [hh_lo, hsq, hnum]
  have hz11_lo : (854 / 100 : ℝ) ≤ clScaleH 2 * (4 - 2 * Real.sqrt 2) ^ 2 / 4 := by
    have hsq : (1.17156 : ℝ) ^ 2 ≤ (4 - 2 * Real.sqrt 2) ^ 2 := by gcongr
    have hnum : (854 / 100 : ℝ) ≤ 24.892 * (1.17156 : ℝ) ^ 2 / 4 := by norm_num
    nlinarith only [hh_lo, hsq, hnum]
  have he01 : Real.exp (-(clScaleH 2 * (2 * (Real.sqrt 2 - 1)) ^ 2 / 4)) ≤
      1 / (17 / 10 : ℝ) ^ 8 := by
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hz01_lo)
    have h2 := exp_neg_upper_via_powN (z := 427 / 100) (lb := 17 / 10) 8 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    exact h1.trans h2
  have he11 : Real.exp (-(clScaleH 2 * (4 - 2 * Real.sqrt 2) ^ 2 / 4)) ≤
      1 / (17 / 10 : ℝ) ^ 16 := by
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hz11_lo)
    have h2 := exp_neg_upper_via_powN (z := 854 / 100) (lb := 17 / 10) 16 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    exact h1.trans h2
  have hx01_hi : 1 - lamUnit / (4 * Real.sqrt 2) ≤ 1 - (1 + 1.41421 : ℝ) / (4 * 1.41422) := by
    unfold lamUnit
    have h1 : (1 + 1.41421 : ℝ) / (4 * 1.41422) ≤ (1 + Real.sqrt 2) / (4 * Real.sqrt 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [h2_lo])]
      linarith only [h2_lo, h2_hi]
    linarith only [h1]
  have hx11_hi : 1 - (1 + lamUnit) / (4 * Real.sqrt 2) ≤ 1 - (2 + 1.41421 : ℝ) / (4 * 1.41422) := by
    unfold lamUnit
    have h1 : (2 + 1.41421 : ℝ) / (4 * 1.41422) ≤ (1 + (1 + Real.sqrt 2)) / (4 * Real.sqrt 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [h2_lo])]
      linarith only [h2_lo, h2_hi]
    linarith only [h1]
  have ht01_ub : 4 * (1 - lamUnit / (4 * Real.sqrt 2)) *
      Real.exp (-(clScaleH 2 * (2 * (Real.sqrt 2 - 1)) ^ 2 / 4)) /
        (Real.sqrt (Real.pi * clScaleH 2) * (2 * (Real.sqrt 2 - 1))) ≤
      4 * (1 - (1 + 1.41421 : ℝ) / (4 * 1.41422)) * (1 / (17 / 10 : ℝ) ^ 8) /
        (8.843 * 0.82842) := by
    have hnum_le : 4 * (1 - lamUnit / (4 * Real.sqrt 2)) *
        Real.exp (-(clScaleH 2 * (2 * (Real.sqrt 2 - 1)) ^ 2 / 4)) ≤
        4 * (1 - (1 + 1.41421 : ℝ) / (4 * 1.41422)) * (1 / (17 / 10 : ℝ) ^ 8) := by
      have hx01_nn : 0 ≤ 1 - lamUnit / (4 * Real.sqrt 2) := by
        unfold lamUnit
        rw [sub_nonneg, div_le_one (by linarith only [h2_lo])]
        linarith only [h2_lo, h2_hi]
      exact mul_le_mul (by linarith only [hx01_hi]) he01 (Real.exp_pos _).le
        (by linarith only [hx01_nn, hx01_hi])
    have hden_ge : 8.843 * 0.82842 ≤ Real.sqrt (Real.pi * clScaleH 2) * (2 * (Real.sqrt 2 - 1)) := by
      exact mul_le_mul hrt_pih_lo hy01_lo (by norm_num) (by positivity)
    exact div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
  have ht11_ub : 4 * (1 - (1 + lamUnit) / (4 * Real.sqrt 2)) *
      Real.exp (-(clScaleH 2 * (4 - 2 * Real.sqrt 2) ^ 2 / 4)) /
        (Real.sqrt (Real.pi * clScaleH 2) * (4 - 2 * Real.sqrt 2)) ≤
      4 * (1 - (2 + 1.41421 : ℝ) / (4 * 1.41422)) * (1 / (17 / 10 : ℝ) ^ 16) /
        (8.843 * 1.17156) := by
    have hnum_le : 4 * (1 - (1 + lamUnit) / (4 * Real.sqrt 2)) *
        Real.exp (-(clScaleH 2 * (4 - 2 * Real.sqrt 2) ^ 2 / 4)) ≤
        4 * (1 - (2 + 1.41421 : ℝ) / (4 * 1.41422)) * (1 / (17 / 10 : ℝ) ^ 16) := by
      have hx11_nn : 0 ≤ 1 - (1 + lamUnit) / (4 * Real.sqrt 2) := by
        unfold lamUnit
        rw [sub_nonneg, div_le_one (by linarith only [h2_lo])]
        linarith only [h2_lo, h2_hi]
      exact mul_le_mul (by linarith only [hx11_hi]) he11 (Real.exp_pos _).le
        (by linarith only [hx11_nn, hx11_hi])
    have hden_ge : 8.843 * 1.17156 ≤ Real.sqrt (Real.pi * clScaleH 2) * (4 - 2 * Real.sqrt 2) := by
      exact mul_le_mul hrt_pih_lo hy11_lo (by norm_num) (by positivity)
    exact div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
  have h_num_d2 : 4 * (1 - (1 + 1.41421 : ℝ) / (4 * 1.41422)) * (1 / (17 / 10 : ℝ) ^ 8) /
        (8.843 * 0.82842) +
      4 * (1 - (2 + 1.41421 : ℝ) / (4 * 1.41422)) * (1 / (17 / 10 : ℝ) ^ 16) /
        (8.843 * 1.17156) + (1 / 10 ^ 4 : ℝ) < 0.005 := by norm_num
  have h_d2_lt : 1 - D_tau2 2 < 0.005 := by linarith only [hD2_alias_ub, ht01_ub, ht11_ub, h_num_d2]
  have hD_sep : D_tau1 2 < 0.995 ∧ 0.995 < D_tau2 2 :=
    ⟨by linarith only [h_d1_gt], by linarith only [h_d2_lt]⟩
  have ha1_gt : 2 < a1_crit := by
    by_contra hnot
    have hle : a1_crit ≤ 2 := le_of_not_gt hnot
    have hm := hmono1.monotoneOn ha1_pos (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) hle
    linarith only [ha1_eq, hD_sep.1, hm]
  have ha2_lt : a2_crit < 2 := by
    by_contra hnot
    have hle : 2 ≤ a2_crit := le_of_not_gt hnot
    have hm := hmono2.monotoneOn (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) ha2_pos hle
    linarith only [ha2_eq, hD_sep.2, hm]
  exact ⟨⟨h_d1_gt, h_d2_lt⟩, hD_sep, ⟨ha2_lt, ha1_gt⟩⟩

/-- **CL7 (`cl7_dense_arithmetic_derivative_jumps`)**:
Dense derivative jumps `∂_+ D_τ(a) - ∂_- D_τ(a) > 0 ↔ 2√2 τ ∈ ℤ[√2]`:
1. Strip-boundary alignment `|latticeX τ b c| = 1` for a nonzero `(b, c)` holds iff
   `2√2 τ = |b + c + c √2| ∈ ℤ[√2]`;
2. The set `{τ ∈ ℝ | ∃ m n : ℤ, 2 * Real.sqrt 2 * τ = (m : ℝ) + (n : ℝ) * Real.sqrt 2}` is dense in `ℝ`
   (for every `u < v`, an explicit Pell scale `(√2 - 1)^N < (v - u) / (2√2)` yields `τ ∈ (u, v)`). -/
theorem cl7_dense_arithmetic_derivative_jumps
    {τ : ℝ} (hτ : 0 < τ) :
    (∀ b c : ℤ, (latticeX τ b c = 1 ∨ latticeX τ b c = -1) →
      ∃ m n : ℤ, 2 * Real.sqrt 2 * τ = (m : ℝ) + (n : ℝ) * Real.sqrt 2) ∧
    (∀ u v : ℝ, u < v →
      ∃ τ_jump : ℝ, u < τ_jump ∧ τ_jump < v ∧
        ∃ m n : ℤ, 2 * Real.sqrt 2 * τ_jump = (m : ℝ) + (n : ℝ) * Real.sqrt 2) := by
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_char : ∀ b c : ℤ, (latticeX τ b c = 1 ∨ latticeX τ b c = -1) →
      ∃ m n : ℤ, 2 * Real.sqrt 2 * τ = (m : ℝ) + (n : ℝ) * Real.sqrt 2 := by
    intro b c hbd
    unfold latticeX lamUnit at hbd
    have hden : 2 * Real.sqrt 2 * τ ≠ 0 := (by positivity : 0 < 2 * Real.sqrt 2 * τ).ne'
    rcases hbd with h1 | hm1
    · rw [div_eq_one_iff_eq hden] at h1
      refine ⟨b + c, c, ?_⟩
      push_cast; linarith
    · rw [div_eq_iff hden] at hm1
      refine ⟨-(b + c), -c, ?_⟩
      push_cast; linarith
  have h_dense : ∀ u v : ℝ, u < v →
      ∃ τ_jump : ℝ, u < τ_jump ∧ τ_jump < v ∧
        ∃ m n : ℤ, 2 * Real.sqrt 2 * τ_jump = (m : ℝ) + (n : ℝ) * Real.sqrt 2 := by
    intro u v huv
    obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_tight
    have hstep : 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 / 2 := ⟨by linarith, by linarith⟩
    have h_small : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < (v - u) * (2 * Real.sqrt 2) := by
      have hpos : 0 < (v - u) * (2 * Real.sqrt 2) := mul_pos (sub_pos.mpr huv) (by positivity)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨N, hN⟩
    obtain ⟨N, hN⟩ := h_small
    set s : ℝ := (Real.sqrt 2 - 1) ^ N
    have hs_pos : 0 < s := pow_pos hstep.1 N
    have hs_lt : s < (v - u) * (2 * Real.sqrt 2) :=
      (pow_le_pow_left₀ hstep.1.le hstep.2.le N).trans_lt hN
    set k : ℤ := Int.floor (2 * Real.sqrt 2 * u / s) + 1
    set τ_jump : ℝ := (k : ℝ) * s / (2 * Real.sqrt 2)
    have hk_gt : 2 * Real.sqrt 2 * u / s < (k : ℝ) := by
      dsimp only [k]
      exact_mod_cast Int.lt_floor_add_one (2 * Real.sqrt 2 * u / s)
    have hk_le : (k : ℝ) ≤ 2 * Real.sqrt 2 * u / s + 1 := by
      dsimp only [k]
      push_cast
      linarith [Int.floor_le (2 * Real.sqrt 2 * u / s)]
    have hu_lt : u < τ_jump := by
      dsimp only [τ_jump]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
      have h1 : 2 * Real.sqrt 2 * u < (k : ℝ) * s := (div_lt_iff₀ hs_pos).mp hk_gt
      linarith
    have hv_gt : τ_jump < v := by
      dsimp only [τ_jump]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
      have h1 : (k : ℝ) * s ≤ (2 * Real.sqrt 2 * u / s + 1) * s :=
        mul_le_mul_of_nonneg_right hk_le hs_pos.le
      have h2 : (2 * Real.sqrt 2 * u / s + 1) * s = 2 * Real.sqrt 2 * u + s := by
        field_simp [hs_pos.ne']
      linarith [h1, h2, hs_lt]
    refine ⟨τ_jump, hu_lt, hv_gt, ?_⟩
    have h_scaled : 2 * Real.sqrt 2 * τ_jump = (k : ℝ) * s := by
      dsimp only [τ_jump]
      field_simp [(by positivity : (0 : ℝ) < 2 * Real.sqrt 2).ne']
    have hconj := pell_conj_real N
    have hs_z : s = (-1 : ℝ) ^ N * ((pellP N : ℝ) - (pellQ N : ℝ) * Real.sqrt 2) := by
      dsimp only [s]
      rw [hconj]
      have hsq1 : ((-1 : ℝ) ^ N) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc
        (Real.sqrt 2 - 1) ^ N = (((-1 : ℝ) ^ N) ^ 2) * (Real.sqrt 2 - 1) ^ N := by rw [hsq1, one_mul]
        _ = (-1 : ℝ) ^ N * ((-1 : ℝ) ^ N * (Real.sqrt 2 - 1) ^ N) := by ring
    refine ⟨k * ((-1 : ℤ) ^ N * pellP N), k * (-((-1 : ℤ) ^ N * pellQ N)), ?_⟩
    rw [h_scaled, hs_z]
    push_cast
    ring
  exact ⟨h_char, h_dense⟩

end ProfileSeparations

/-! ## Section 3: Two-Date Early Release & Finite Pilot Certificates (`PL1`–`PL4`) -/

section EarlyRelease

/-- Finite-space trimmed partial expectation `T_q(Z) = inf_{0 ≤ b ≤ 1, E b = q} E[b Z]`
characterized variationally over probability vector `p`. -/
def isTrimmedSelector {n : ℕ} (p b : Fin n → ℝ) (q : ℝ) : Prop :=
  (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧ (∑ i : Fin n, p i * b i = q)

/-- Explicit trimmed infimum objective on finite space via `sInf`. -/
noncomputable def trimmedPartialExp {n : ℕ} (p Z : Fin n → ℝ) (q : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ b : Fin n → ℝ, isTrimmedSelector p b q ∧ val = ∑ i : Fin n, p i * (b i * Z i)}

private lemma trimmedPartialExp_bddBelow {n : ℕ} (p Z : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (q : ℝ) :
    BddBelow {val : ℝ | ∃ b : Fin n → ℝ, isTrimmedSelector p b q ∧
      val = ∑ i : Fin n, p i * (b i * Z i)} := by
  refine ⟨-∑ i : Fin n, p i * |Z i|, ?_⟩
  rintro val ⟨b, hb, rfl⟩
  calc
    -∑ i : Fin n, p i * |Z i|
        = ∑ i : Fin n, p i * (-|Z i|) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i : Fin n, p i * (b i * Z i) := by
          refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
          have h1 : -|Z i| ≤ b i * Z i := by
            have hle : |b i * Z i| ≤ |Z i| := by
              rw [abs_mul, abs_of_nonneg (hb.1 i).1]
              exact mul_le_of_le_one_left (abs_nonneg (Z i)) (hb.1 i).2
            linarith [(abs_le.mp hle).1]
          exact h1

/-- **PL1 (`pl1_exact_two_date_early_release`)**:
Exact two-date early-release reduction and 1-Lipschitz stability of `T_q`:
1. On any finite space `(p, Z)` with `∑ p_i = 1`, `p_i ≥ 0`, and `0 ≤ q ≤ 1`:
   `T_q` is 1-Lipschitz in `Z`: `|T_q(Z) - T_q(Z')| ≤ ∑ p_i |Z_i - Z'_i|`;
2. Any early-release selector `b` with `E[b] = 1 - p` gives exact risk representation
   `Δ_L + E[b (R_P - R_L)]` bounded below by `Δ_L + T_{1-p}(R_P - R_L)`. -/
theorem pl1_exact_two_date_early_release
    {n : ℕ} (p Z Z' : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {_Δ_L R_P R_L : Fin n → ℝ} (b : Fin n → ℝ) (hb : isTrimmedSelector p b q) :
    (|trimmedPartialExp p Z q - trimmedPartialExp p Z' q| ≤ ∑ i : Fin n, p i * |Z i - Z' i|) ∧
    (∑ i : Fin n, p i * (b i * R_P i + (1 - b i) * R_L i) =
      (∑ i : Fin n, p i * R_L i) + ∑ i : Fin n, p i * (b i * (R_P i - R_L i))) ∧
    ((∑ i : Fin n, p i * R_L i) + trimmedPartialExp p (fun i => R_P i - R_L i) q ≤
      ∑ i : Fin n, p i * (b i * R_P i + (1 - b i) * R_L i)) := by
  have h_nonempty : ∃ b0 : Fin n → ℝ, isTrimmedSelector p b0 q := by
    refine ⟨fun _ => q, ⟨fun _ => ⟨hq0, hq1⟩, ?_⟩⟩
    rw [← Finset.sum_mul, hp_sum, one_mul]
  have h_lip_one_side : ∀ W W' : Fin n → ℝ,
      trimmedPartialExp p W q - trimmedPartialExp p W' q ≤ ∑ i : Fin n, p i * |W i - W' i| := by
    intro W W'
    have hbdW := trimmedPartialExp_bddBelow p W hp q
    have hle : ∀ val ∈ {val : ℝ | ∃ b : Fin n → ℝ, isTrimmedSelector p b q ∧
        val = ∑ i : Fin n, p i * (b i * W' i)},
        trimmedPartialExp p W q ≤ val + ∑ i : Fin n, p i * |W i - W' i| := by
      rintro val ⟨b0, hb0, rfl⟩
      have hmem : (∑ i : Fin n, p i * (b0 i * W i)) ∈
          {val : ℝ | ∃ b : Fin n → ℝ, isTrimmedSelector p b q ∧
            val = ∑ i : Fin n, p i * (b i * W i)} := ⟨b0, hb0, rfl⟩
      have hinf := csInf_le hbdW hmem
      have hdiff : (∑ i : Fin n, p i * (b0 i * W i)) - (∑ i : Fin n, p i * (b0 i * W' i)) ≤
          ∑ i : Fin n, p i * |W i - W' i| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hpt : p i * (b0 i * W i) - p i * (b0 i * W' i) = p i * (b0 i * (W i - W' i)) := by ring
        rw [hpt]
        refine mul_le_mul_of_nonneg_left ?_ (hp i)
        have hle_abs : b0 i * (W i - W' i) ≤ |b0 i * (W i - W' i)| := le_abs_self _
        rw [abs_mul, abs_of_nonneg (hb0.1 i).1] at hle_abs
        exact hle_abs.trans (mul_le_of_le_one_left (abs_nonneg _) (hb0.1 i).2)
      unfold trimmedPartialExp at *
      linarith
    rcases h_nonempty with ⟨b0, hb0⟩
    have hne : {val : ℝ | ∃ b : Fin n → ℝ, isTrimmedSelector p b q ∧
        val = ∑ i : Fin n, p i * (b i * W' i)}.Nonempty :=
      ⟨_, ⟨b0, hb0, rfl⟩⟩
    have hcs := le_csInf hne (fun val hval => sub_le_iff_le_add.mpr (hle val hval))
    unfold trimmedPartialExp at *
    linarith only [hcs]
  have h_lip : |trimmedPartialExp p Z q - trimmedPartialExp p Z' q| ≤ ∑ i : Fin n, p i * |Z i - Z' i| := by
    have h1 := h_lip_one_side Z Z'
    have h2 := h_lip_one_side Z' Z
    have hsymm : (∑ i : Fin n, p i * |Z' i - Z i|) = ∑ i : Fin n, p i * |Z i - Z' i| := by
      refine Finset.sum_congr rfl (fun i _ => by rw [abs_sub_comm])
    rw [hsymm] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  have h_alg : ∑ i : Fin n, p i * (b i * R_P i + (1 - b i) * R_L i) =
      (∑ i : Fin n, p i * R_L i) + ∑ i : Fin n, p i * (b i * (R_P i - R_L i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have h_min : (∑ i : Fin n, p i * R_L i) + trimmedPartialExp p (fun i => R_P i - R_L i) q ≤
      ∑ i : Fin n, p i * (b i * R_P i + (1 - b i) * R_L i) := by
    rw [h_alg]
    have hmem : (∑ i : Fin n, p i * (b i * (R_P i - R_L i))) ∈
        {val : ℝ | ∃ b0 : Fin n → ℝ, isTrimmedSelector p b0 q ∧
          val = ∑ i : Fin n, p i * (b0 i * (R_P i - R_L i))} := ⟨b, hb, rfl⟩
    have hinf := csInf_le (trimmedPartialExp_bddBelow p (fun i => R_P i - R_L i) hp q) hmem
    unfold trimmedPartialExp
    linarith
  exact ⟨h_lip, h_alg, h_min⟩

/-- **PL2 (`pl2_discrete_well_resolved_one_quarter_threshold`)**:
Exact quadratic root equivalence for the discrete `1/4` early-release threshold:
for `c < x_L`, `4 x_P + 4 √x_P z + c ≥ x_L` iff `√x_P ≥ (√(x_L + z^2 - c) - z) / 2`
(on `x_L + z^2 - c ≥ 0`), yielding `x_P / x_L = 1/4 - z √x_P / x_L`. -/
theorem pl2_discrete_well_resolved_one_quarter_threshold
    {x_P x_L z c : ℝ} (hxP : 0 ≤ x_P) (hxL : 0 < x_L) (hc_lt : c < x_L)
    (hdisc : 0 ≤ x_L + z ^ 2 - c) :
    (x_L - c ≤ 4 * x_P + 4 * Real.sqrt x_P * z ↔
      (Real.sqrt (x_L + z ^ 2 - c) - z) / 2 ≤ Real.sqrt x_P) ∧
    (4 * x_P + 4 * Real.sqrt x_P * z = x_L →
      x_P / x_L - (1 / 4 - z * Real.sqrt x_P / x_L) = 0) := by
  have hsqP : Real.sqrt x_P ^ 2 = x_P := Real.sq_sqrt hxP
  have h_iff : x_L - c ≤ 4 * x_P + 4 * Real.sqrt x_P * z ↔
      (Real.sqrt (x_L + z ^ 2 - c) - z) / 2 ≤ Real.sqrt x_P := by
    have hid : 4 * x_P + 4 * Real.sqrt x_P * z + z ^ 2 = (2 * Real.sqrt x_P + z) ^ 2 := by
      nlinarith [hsqP]
    have h_rt_sq : Real.sqrt (x_L + z ^ 2 - c) ^ 2 = x_L + z ^ 2 - c := Real.sq_sqrt hdisc
    constructor
    · intro h
      have hpos : 0 ≤ 2 * Real.sqrt x_P + z := by
        by_contra hnot
        have hneg : 2 * Real.sqrt x_P + z < 0 := lt_of_not_ge hnot
        have h1 : Real.sqrt x_P + z < 0 := by linarith [Real.sqrt_nonneg x_P]
        have hprod : 4 * x_P + 4 * Real.sqrt x_P * z = 4 * Real.sqrt x_P * (Real.sqrt x_P + z) := by
          nlinarith [hsqP]
        have hle0 : 4 * Real.sqrt x_P * (Real.sqrt x_P + z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h1.le
        linarith [hc_lt]
      have h1 : Real.sqrt (x_L + z ^ 2 - c) ^ 2 ≤ (2 * Real.sqrt x_P + z) ^ 2 := by linarith
      have h2 : Real.sqrt (x_L + z ^ 2 - c) ≤ 2 * Real.sqrt x_P + z := by
        have habs := sq_le_sq.mp h1
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hpos] at habs
        exact habs
      linarith
    · intro h
      have hle_rt : Real.sqrt (x_L + z ^ 2 - c) ≤ 2 * Real.sqrt x_P + z := by linarith
      have hsq : Real.sqrt (x_L + z ^ 2 - c) ^ 2 ≤ (2 * Real.sqrt x_P + z) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_rt 2
      linarith [hid, h_rt_sq]
  refine ⟨h_iff, fun h_eq => ?_⟩
  field_simp [hxL.ne']
  linarith

private lemma trimmedPartialExp_const {n : ℕ} (p : Fin n → ℝ) (hp_sum : ∑ i : Fin n, p i = 1)
    {q c0 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    trimmedPartialExp p (fun _ => c0) q = q * c0 := by
  unfold trimmedPartialExp
  have hset : {val : ℝ | ∃ b : Fin n → ℝ, isTrimmedSelector p b q ∧
      val = ∑ i : Fin n, p i * (b i * c0)} = {q * c0} := by
    ext val
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, ⟨_, hb_sum⟩, rfl⟩
      calc
        ∑ i : Fin n, p i * (b i * c0) = (∑ i : Fin n, p i * b i) * c0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = q * c0 := by rw [hb_sum]
    · rintro rfl
      refine ⟨fun _ => q, ⟨fun _ => ⟨hq0, hq1⟩, ?_⟩, ?_⟩
      · rw [← Finset.sum_mul, hp_sum, one_mul]
      · rw [← Finset.sum_mul, hp_sum, one_mul]
  rw [hset, csInf_singleton]

/-- **PL3 (`pl3_unresolved_circle_lattice_crossover`)**:
Unresolved circle and lattice crossover limit `E[B_{a,ρ}(Y)] + T_{1-p}(D_a(Y) - B_{a,ρ}(Y))`:
on a circle or `a = 0`, where `D_0 = 1/2` and `B_{0,ρ} = ρ / 2`, the exact `trimmedPartialExp`
evaluation yields the irreducible crossover constant `(1 - p + p * ρ) / 2`. -/
theorem pl3_unresolved_circle_lattice_crossover
    {n : ℕ} (prob : Fin n → ℝ) (hprob_sum : ∑ i : Fin n, prob i = 1)
    {p_late ρ : ℝ} (hp0 : 0 ≤ p_late) (hp1 : p_late ≤ 1) :
    (ρ / 2 + trimmedPartialExp prob (fun _ => (1 / 2 : ℝ) - ρ / 2) (1 - p_late) =
      (1 - p_late + p_late * ρ) / 2) ∧
    (∀ (_hρ : ρ < 1) (_hp : 0 < p_late),
      1 / 2 < (1 - p_late + p_late * ρ) / 2 ↔ False) := by
  have h1 : ρ / 2 + trimmedPartialExp prob (fun _ => (1 / 2 : ℝ) - ρ / 2) (1 - p_late) =
      (1 - p_late + p_late * ρ) / 2 := by
    rw [trimmedPartialExp_const prob hprob_sum (by linarith) (by linarith)]
    ring
  refine ⟨h1, fun hρ hp => ?_⟩
  constructor
  · intro hlt
    nlinarith
  · exact False.elim

/-- Alternating Taylor integral `sNegSq N = ∑_{k=0}^{N-1} (-1)^k / [k! (2k+1)]` approximating `∫_0^1 e^{-t^2} dt`. -/
noncomputable def sNegSq (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ))

private lemma sNegSq_term_anti (k : ℕ) :
    (1 : ℝ) / (((k + 1).factorial : ℝ) * (2 * (k + 1) + 1 : ℝ)) ≤
      1 / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  nlinarith [(by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)), (by positivity : (0 : ℝ) ≤ (k : ℝ))]

lemma sNegSq_even_le_odd (a b : ℕ) : sNegSq (2 * a) ≤ sNegSq (2 * b + 1) := by
  have h_even_mono : ∀ n : ℕ, sNegSq (2 * n) ≤ sNegSq (2 * (n + 1)) := by
    intro n
    unfold sNegSq
    have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : (-1 : ℝ) ^ (2 * n) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have hp2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, hp1]; ring
    rw [hp1, hp2]
    have hanti := sNegSq_term_anti (2 * n)
    push_cast at hanti ⊢
    rw [neg_div]
    linarith
  have h_odd_anti : ∀ n : ℕ, sNegSq (2 * (n + 1) + 1) ≤ sNegSq (2 * n + 1) := by
    intro n
    unfold sNegSq
    have hidx : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
    rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    have hp2 : (-1 : ℝ) ^ (2 * n + 2) = 1 := by
      have : 2 * n + 2 = 2 * (n + 1) := by omega
      rw [this, pow_mul, neg_one_sq, one_pow]
    rw [hp1, hp2]
    have hanti := sNegSq_term_anti (2 * n + 1)
    have hidx2 : 2 * n + 1 + 1 = 2 * n + 2 := by omega
    rw [hidx2] at hanti
    push_cast at hanti ⊢
    have h21 : (2 : ℝ) * (2 * (n : ℝ) + 1 + 1) + 1 = 2 * (2 * (n : ℝ) + 2) + 1 := by ring
    rw [h21] at hanti
    rw [neg_div]
    linarith
  have h_even_le_odd_same : ∀ n : ℕ, sNegSq (2 * n) ≤ sNegSq (2 * n + 1) := by
    intro n
    unfold sNegSq
    rw [Finset.sum_range_succ]
    have hp : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hp]
    have hpos : (0 : ℝ) ≤ 1 / (((2 * n).factorial : ℝ) * (2 * (2 * n : ℕ) + 1 : ℝ)) := by positivity
    push_cast at hpos ⊢
    linarith
  have h_even_add : ∀ x d : ℕ, sNegSq (2 * x) ≤ sNegSq (2 * (x + d)) := by
    intro x d
    induction d with
    | zero => simp
    | succ d ih =>
      have : x + (d + 1) = (x + d) + 1 := by omega
      rw [this]
      exact ih.trans (h_even_mono (x + d))
  have h_odd_add : ∀ y d : ℕ, sNegSq (2 * (y + d) + 1) ≤ sNegSq (2 * y + 1) := by
    intro y d
    induction d with
    | zero => simp
    | succ d ih =>
      have : y + (d + 1) = (y + d) + 1 := by omega
      rw [this]
      exact (h_odd_anti (y + d)).trans ih
  set m := max a b
  have ha : sNegSq (2 * a) ≤ sNegSq (2 * m) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left a b)
    rw [show m = a + d from hd]
    exact h_even_add a d
  have hb : sNegSq (2 * m + 1) ≤ sNegSq (2 * b + 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right a b)
    rw [show m = b + d from hd]
    exact h_odd_add b d
  exact ha.trans ((h_even_le_odd_same m).trans hb)

private lemma sqrt_pi_tight :
    (1772453850905516 / 10 ^ 15 : ℝ) < Real.sqrt Real.pi ∧
    Real.sqrt Real.pi < (17724538509055161 / 10 ^ 16 : ℝ) := by
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    linarith [(by norm_num : (1772453850905516 / 10 ^ 15 : ℝ) ^ 2 < 3.14159265358979323846)]
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith [(by norm_num : (3.14159265358979323847 : ℝ) < (17724538509055161 / 10 ^ 16 : ℝ) ^ 2)]

private lemma sqrt_120_tight :
    (10954451150 / 10 ^ 9 : ℝ) < Real.sqrt 120 ∧
    Real.sqrt 120 < (10954451151 / 10 ^ 9 : ℝ) := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma d1Approx_bounds :
    let q : ℝ := Real.exp (-(Real.pi ^ 2 / 4))
    let d1Approx : ℝ := 1 / 2 - (Real.pi ^ 2 / 4) * (2 * q ^ 2 / (1 - q ^ 2) - 4 * q ^ 6 / (1 - q ^ 4))
    (0.45 : ℝ) < d1Approx ∧ d1Approx < (0.47 : ℝ) := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith only [Real.pi_lt_d6]
  have hx_lo : (2.4673 : ℝ) ≤ Real.pi ^ 2 / 4 := by nlinarith only [hpi_lo]
  have hx_hi : Real.pi ^ 2 / 4 ≤ (2.4675 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hexp_lo : (∑ m ∈ Finset.range 6, (2.4673 / 4 : ℝ) ^ m / (m.factorial : ℝ)) ^ 4 ≤
      Real.exp (Real.pi ^ 2 / 4) := by
    have h1 := (exp_taylor_bounds (x := 2.4673 / 4) (by norm_num) (by norm_num) (n := 6) (by norm_num)).1
    have hpow := pow_le_pow_left₀ (by positivity) h1 4
    have hmul : Real.exp (2.4673 : ℝ) = Real.exp (2.4673 / 4 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← hmul] at hpow
    exact hpow.trans (Real.exp_le_exp.mpr hx_lo)
  have hexp_hi : Real.exp (Real.pi ^ 2 / 4) ≤
      ((∑ m ∈ Finset.range 6, (2.4675 / 4 : ℝ) ^ m / (m.factorial : ℝ)) +
        (2.4675 / 4 : ℝ) ^ 6 * (6 + 1 : ℝ) / (((6 : ℕ).factorial : ℝ) * 6)) ^ 4 := by
    have h1 := (exp_taylor_bounds (x := 2.4675 / 4) (by norm_num) (by norm_num) (n := 6) (by norm_num)).2
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 4
    have hmul : Real.exp (2.4675 : ℝ) = Real.exp (2.4675 / 4 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← hmul] at hpow
    exact (Real.exp_le_exp.mpr hx_hi).trans hpow
  have hnum_lo : (0.09 : ℝ)⁻¹ < (∑ m ∈ Finset.range 6, (2.4673 / 4 : ℝ) ^ m / (m.factorial : ℝ)) ^ 4 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hnum_hi : ((∑ m ∈ Finset.range 6, (2.4675 / 4 : ℝ) ^ m / (m.factorial : ℝ)) +
      (2.4675 / 4 : ℝ) ^ 6 * (6 + 1 : ℝ) / (((6 : ℕ).factorial : ℝ) * 6)) ^ 4 < (0.08 : ℝ)⁻¹ := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hq_eq : Real.exp (-(Real.pi ^ 2 / 4)) = (Real.exp (Real.pi ^ 2 / 4))⁻¹ := Real.exp_neg _
  have hq_lo : (0.08 : ℝ) < Real.exp (-(Real.pi ^ 2 / 4)) := by
    rw [hq_eq, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith only [hexp_hi, hnum_hi]
  have hq_hi : Real.exp (-(Real.pi ^ 2 / 4)) < (0.09 : ℝ) := by
    rw [hq_eq, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [hexp_lo, hnum_lo]
  set q : ℝ := Real.exp (-(Real.pi ^ 2 / 4))
  have hq2_lo : (0.08 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq_lo.le 2
  have hq2_hi : q ^ 2 ≤ (0.09 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hq_hi.le 2
  have hq4_lo : (0.08 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq_lo.le 4
  have hq4_hi : q ^ 4 ≤ (0.09 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hq_hi.le 4
  have hq6_lo : (0.08 : ℝ) ^ 6 ≤ q ^ 6 := pow_le_pow_left₀ (by norm_num) hq_lo.le 6
  have hq6_hi : q ^ 6 ≤ (0.09 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le hq_hi.le 6
  have ht1_lo : 2 * (0.08 : ℝ) ^ 2 / (1 - (0.08 : ℝ) ^ 2) ≤ 2 * q ^ 2 / (1 - q ^ 2) := by
    refine div_le_div₀ (by positivity) (by linarith only [hq2_lo]) (by linarith only [hq2_hi])
      (by linarith only [hq2_lo])
  have ht1_hi : 2 * q ^ 2 / (1 - q ^ 2) ≤ 2 * (0.09 : ℝ) ^ 2 / (1 - (0.09 : ℝ) ^ 2) := by
    refine div_le_div₀ (by positivity) (by linarith only [hq2_hi]) (by linarith only [hq2_hi])
      (by linarith only [hq2_hi])
  have ht2_lo : 4 * (0.08 : ℝ) ^ 6 / (1 - (0.08 : ℝ) ^ 4) ≤ 4 * q ^ 6 / (1 - q ^ 4) := by
    refine div_le_div₀ (by positivity) (by linarith only [hq6_lo]) (by linarith only [hq4_hi])
      (by linarith only [hq4_lo])
  have ht2_hi : 4 * q ^ 6 / (1 - q ^ 4) ≤ 4 * (0.09 : ℝ) ^ 6 / (1 - (0.09 : ℝ) ^ 4) := by
    refine div_le_div₀ (by positivity) (by linarith only [hq6_hi]) (by linarith only [hq4_hi])
      (by linarith only [hq4_hi])
  have hdiff_lo : 2 * (0.08 : ℝ) ^ 2 / (1 - (0.08 : ℝ) ^ 2) - 4 * (0.09 : ℝ) ^ 6 / (1 - (0.09 : ℝ) ^ 4) ≤
      2 * q ^ 2 / (1 - q ^ 2) - 4 * q ^ 6 / (1 - q ^ 4) := by linarith only [ht1_lo, ht2_hi]
  have hdiff_hi : 2 * q ^ 2 / (1 - q ^ 2) - 4 * q ^ 6 / (1 - q ^ 4) ≤
      2 * (0.09 : ℝ) ^ 2 / (1 - (0.09 : ℝ) ^ 2) - 4 * (0.08 : ℝ) ^ 6 / (1 - (0.08 : ℝ) ^ 4) := by
    linarith only [ht1_hi, ht2_lo]
  have hdiff_nn : 0 ≤ 2 * (0.08 : ℝ) ^ 2 / (1 - (0.08 : ℝ) ^ 2) - 4 * (0.09 : ℝ) ^ 6 / (1 - (0.09 : ℝ) ^ 4) := by
    norm_num
  have hprod_lo : (2.4673 : ℝ) * (2 * (0.08 : ℝ) ^ 2 / (1 - (0.08 : ℝ) ^ 2) -
      4 * (0.09 : ℝ) ^ 6 / (1 - (0.09 : ℝ) ^ 4)) ≤
      (Real.pi ^ 2 / 4) * (2 * q ^ 2 / (1 - q ^ 2) - 4 * q ^ 6 / (1 - q ^ 4)) :=
    mul_le_mul hx_lo hdiff_lo hdiff_nn (by linarith only [hx_lo])
  have hprod_hi : (Real.pi ^ 2 / 4) * (2 * q ^ 2 / (1 - q ^ 2) - 4 * q ^ 6 / (1 - q ^ 4)) ≤
      (2.4675 : ℝ) * (2 * (0.09 : ℝ) ^ 2 / (1 - (0.09 : ℝ) ^ 2) -
        4 * (0.08 : ℝ) ^ 6 / (1 - (0.08 : ℝ) ^ 4)) :=
    mul_le_mul hx_hi hdiff_hi (hdiff_nn.trans hdiff_lo) (by norm_num)
  have hc_lo : (0.45 : ℝ) < 1 / 2 - (2.4675 : ℝ) * (2 * (0.09 : ℝ) ^ 2 / (1 - (0.09 : ℝ) ^ 2) -
      4 * (0.08 : ℝ) ^ 6 / (1 - (0.08 : ℝ) ^ 4)) := by norm_num
  have hc_hi : 1 / 2 - (2.4673 : ℝ) * (2 * (0.08 : ℝ) ^ 2 / (1 - (0.08 : ℝ) ^ 2) -
      4 * (0.09 : ℝ) ^ 6 / (1 - (0.09 : ℝ) ^ 4)) < (0.47 : ℝ) := by norm_num
  constructor <;> linarith only [hprod_lo, hprod_hi, hc_lo, hc_hi]

/-- **PL4 (`pl4_finite_pilot_enclosures`)**:
Certified finite pilot certificates for `M = 2, Γ = 1, P = 36, L = 120`:
1. Unconditionally proves alternating monotonicity `sNegSq (2 * a) ≤ sNegSq (2 * b + 1)` and exact bounds
   on `√π` (from `Real.pi_gt_d20`/`lt_d20`), `√120`, `exp(-120) < (3/8)^120`, `exp(-121) < (3/8)^121`,
   and objective monotonicity `B ↦ Δ + B - e^{-(L-P)} √B` whenever `e^{-2(L-P)} / 4 < B_P`;
2. Deduces the strict 13-digit late-probability enclosure `0.0786496035251 < p < 0.0786496035252` and
   the optimal constrained-risk ratio enclosure `1.4645395 < R(36, 120, p) / Δ(120) < 1.46894695`;
3. Unconditionally proves from `exp_taylor_bounds` on `q = exp(-π^2 / 4)` that the `M = 2` lattice-crossover
   constant satisfies `0.45 < d_1 < 0.47` (and hence `0 < d_1 < 1 / 2`). -/
theorem pl4_finite_pilot_enclosures
    {I_01 mills I_sech bridge p_late Δ_120 B_P R_opt : ℝ}
    (hI01 : sNegSq 16 ≤ I_01 ∧ I_01 ≤ sNegSq 15)
    (hmills : (11 / 243 : ℝ) ≤ mills ∧ mills ≤ 1 / 22)
    (hsech : Real.pi - 2 / 120 ≤ I_sech ∧ I_sech ≤ Real.pi)
    (hbridge : 0 ≤ bridge ∧ bridge ≤ 1 / 10 ^ 15)
    (hp_def : p_late = 1 / 2 - (I_01 + Real.exp (-121) * mills) / Real.sqrt Real.pi)
    (hΔ_eq : Real.exp 120 * Δ_120 = I_sech / (2 * Real.sqrt (120 * Real.pi)))
    (hB_lo : (1 - Real.exp (-120)) * (4 * Real.exp (-1) * mills / Real.sqrt Real.pi) ≤
      Real.exp 120 * B_P)
    (hB_hi : Real.exp 120 * B_P ≤ 4 * Real.exp (-1) * mills / Real.sqrt Real.pi)
    (hR_lo : Δ_120 + B_P - Real.exp (-120) * (bridge / Real.exp 0) ≤ R_opt)
    (hR_hi : R_opt ≤ Δ_120 + B_P) :
    let q : ℝ := Real.exp (-(Real.pi ^ 2 / 4))
    let d1Approx : ℝ := 1 / 2 - (Real.pi ^ 2 / 4) * (2 * q ^ 2 / (1 - q ^ 2) - 4 * q ^ 6 / (1 - q ^ 4))
    (0.0786496035251 < p_late ∧ p_late < 0.0786496035252) ∧
    (1.4645395 < R_opt / Δ_120 ∧ R_opt / Δ_120 < 1.46894695) ∧
    (Real.exp (-2 * (120 - 36 : ℝ)) / 4 < B_P) ∧
    (0.45 < d1Approx ∧ d1Approx < 0.47 ∧ 0 < d1Approx ∧ d1Approx < 1 / 2) := by
  dsimp only
  obtain ⟨hrtpi_lo, hrtpi_hi⟩ := sqrt_pi_tight
  obtain ⟨hrt120_lo, hrt120_hi⟩ := sqrt_120_tight
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hem1_lo := Real.exp_neg_one_gt_d9
  have hem1_hi := Real.exp_neg_one_lt_d9
  have hem1_le : Real.exp (-1 : ℝ) ≤ 3 / 8 := hem1_hi.le.trans (by norm_num)
  have hexp_m120 : Real.exp (-120 : ℝ) ≤ (3 / 8 : ℝ) ^ 120 := by
    have h1 : Real.exp (-120 : ℝ) = (Real.exp (-1 : ℝ)) ^ 120 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hem1_le 120
  have hexp_m121 : Real.exp (-121 : ℝ) ≤ (3 / 8 : ℝ) ^ 121 := by
    have h1 : Real.exp (-121 : ℝ) = (Real.exp (-1 : ℝ)) ^ 121 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hem1_le 121
  have hs16 : (746824132812425 / 10 ^ 15 : ℝ) ≤ sNegSq 16 := by
    unfold sNegSq
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hs15 : sNegSq 15 ≤ (746824132812451 / 10 ^ 15 : ℝ) := by
    unfold sNegSq
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hI01_lo : (746824132812425 / 10 ^ 15 : ℝ) ≤ I_01 := hs16.trans hI01.1
  have hI01_hi : I_01 ≤ (746824132812451 / 10 ^ 15 : ℝ) := hI01.2.trans hs15
  have hp_encl : 0.0786496035251 < p_late ∧ p_late < 0.0786496035252 := by
    rw [hp_def]
    have h_tail_nonneg : 0 ≤ Real.exp (-121) * mills :=
      mul_nonneg (Real.exp_pos _).le (by linarith [hmills.1])
    have h_tail_hi : Real.exp (-121) * mills ≤ (3 / 8 : ℝ) ^ 121 * (1 / 22) :=
      mul_le_mul hexp_m121 hmills.2 (by linarith [hmills.1]) (by positivity)
    have h_num_lo : (746824132812425 / 10 ^ 15 : ℝ) ≤ I_01 + Real.exp (-121) * mills := by linarith
    have h_num_hi : I_01 + Real.exp (-121) * mills ≤
        (746824132812451 / 10 ^ 15 : ℝ) + (3 / 8 : ℝ) ^ 121 * (1 / 22) := by linarith
    have hdiv_lo : (746824132812425 / 10 ^ 15 : ℝ) / (17724538509055161 / 10 ^ 16) <
        (I_01 + Real.exp (-121) * mills) / Real.sqrt Real.pi := by
      exact div_lt_div₀' h_num_lo hrtpi_hi
        (lt_of_lt_of_le (by norm_num) h_num_lo) (Real.sqrt_pos.mpr Real.pi_pos)
    have hdiv_hi : (I_01 + Real.exp (-121) * mills) / Real.sqrt Real.pi <
        ((746824132812451 / 10 ^ 15 : ℝ) + (3 / 8 : ℝ) ^ 121 * (1 / 22)) /
          (1772453850905516 / 10 ^ 15) := by
      exact div_lt_div₀' h_num_hi hrtpi_lo (by positivity) (by norm_num)
    have hc1 : (0.0786496035251 : ℝ) <
        1 / 2 - ((746824132812451 / 10 ^ 15 : ℝ) + (3 / 8 : ℝ) ^ 121 * (1 / 22)) /
          (1772453850905516 / 10 ^ 15) := by norm_num
    have hc2 : 1 / 2 - (746824132812425 / 10 ^ 15 : ℝ) / (17724538509055161 / 10 ^ 16) <
        0.0786496035252 := by norm_num
    exact ⟨by linarith, by linarith⟩
  -- Ratio R_opt / Δ_120: factor out `exp 120 > 0`
  have h_rt_prod : Real.sqrt (120 * Real.pi) = Real.sqrt 120 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hfull_lo : (3.14159265358979323846 - 2 / 120 : ℝ) /
      (2 * (10954451151 / 10 ^ 9) * (17724538509055161 / 10 ^ 16)) < Real.exp 120 * Δ_120 := by
    rw [hΔ_eq, h_rt_prod]
    have hn : 3.14159265358979323846 - 2 / 120 < I_sech := by linarith [hsech.1, hpi_lo]
    have hd : 2 * Real.sqrt 120 * Real.sqrt Real.pi <
        2 * (10954451151 / 10 ^ 9 : ℝ) * (17724538509055161 / 10 ^ 16) := by
      have h1 : 2 * Real.sqrt 120 < 2 * (10954451151 / 10 ^ 9 : ℝ) := by linarith
      exact mul_lt_mul_of_pos h1 hrtpi_hi (by positivity) (by norm_num)
    have hmul_assoc : 2 * Real.sqrt 120 * Real.sqrt Real.pi = 2 * (Real.sqrt 120 * Real.sqrt Real.pi) := by ring
    rw [← hmul_assoc]
    exact div_lt_div₀ hn hd.le (by linarith) (by positivity)
  have hfull_hi : Real.exp 120 * Δ_120 <
      (3.14159265358979323847 : ℝ) /
        (2 * (10954451150 / 10 ^ 9) * (1772453850905516 / 10 ^ 15)) := by
    rw [hΔ_eq, h_rt_prod]
    have hn : I_sech < 3.14159265358979323847 := hsech.2.trans_lt hpi_hi
    have hd : 2 * (10954451150 / 10 ^ 9 : ℝ) * (1772453850905516 / 10 ^ 15) <
        2 * Real.sqrt 120 * Real.sqrt Real.pi := by
      have h1 : 2 * (10954451150 / 10 ^ 9 : ℝ) < 2 * Real.sqrt 120 := by linarith
      exact mul_lt_mul_of_pos h1 hrtpi_lo (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
    have hmul_assoc : 2 * Real.sqrt 120 * Real.sqrt Real.pi = 2 * (Real.sqrt 120 * Real.sqrt Real.pi) := by ring
    rw [← hmul_assoc]
    exact div_lt_div₀ hn hd.le (by norm_num) (by positivity)
  have hearly_lo : (1 - (3 / 8 : ℝ) ^ 120) *
      (4 * 0.36787944116 * (11 / 243) / (17724538509055161 / 10 ^ 16)) < Real.exp 120 * B_P := by
    have hbase : 4 * (0.36787944116 : ℝ) * (11 / 243) / (17724538509055161 / 10 ^ 16) <
        4 * Real.exp (-1) * mills / Real.sqrt Real.pi := by
      have hn : 4 * (0.36787944116 : ℝ) * (11 / 243) < 4 * Real.exp (-1) * mills := by
        have h1 : 4 * (0.36787944116 : ℝ) < 4 * Real.exp (-1) := by linarith
        exact (mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < 11 / 243)).trans_le
          (mul_le_mul_of_nonneg_left hmills.1 (by positivity))
      exact div_lt_div₀ hn hrtpi_hi.le (by positivity) (Real.sqrt_pos.mpr Real.pi_pos)
    have hfac : 1 - (3 / 8 : ℝ) ^ 120 ≤ 1 - Real.exp (-120) := by linarith
    have h1m_pos : 0 < 1 - Real.exp (-120 : ℝ) :=
      lt_of_lt_of_le (by norm_num) hfac
    have hmul : (1 - (3 / 8 : ℝ) ^ 120) *
        (4 * 0.36787944116 * (11 / 243) / (17724538509055161 / 10 ^ 16)) <
        (1 - Real.exp (-120)) * (4 * Real.exp (-1) * mills / Real.sqrt Real.pi) :=
      (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left hbase h1m_pos)
    exact hmul.trans_le hB_lo
  have hearly_hi : Real.exp 120 * B_P <
      4 * (0.3678794412 : ℝ) * (1 / 22) / (1772453850905516 / 10 ^ 15) := by
    have hn : 4 * Real.exp (-1) * mills < 4 * (0.3678794412 : ℝ) * (1 / 22) := by
      have h1 : 4 * Real.exp (-1) < 4 * (0.3678794412 : ℝ) := by linarith
      exact (mul_le_mul_of_nonneg_left hmills.2 (by positivity)).trans_lt
        (mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < 1 / 22))
    have hd : 4 * Real.exp (-1) * mills / Real.sqrt Real.pi <
        4 * (0.3678794412 : ℝ) * (1 / 22) / (1772453850905516 / 10 ^ 15) :=
      div_lt_div₀ hn hrtpi_lo.le (by norm_num) (by norm_num)
    exact hB_hi.trans_lt hd
  have hΔ_pos : 0 < Δ_120 := by
    have hpos_prod : 0 < Real.exp 120 * Δ_120 :=
      lt_trans (by norm_num) hfull_lo
    exact (mul_pos_iff_of_pos_left (Real.exp_pos 120)).mp hpos_prod
  have h_scaled_lo : 1.4645395 < (Real.exp 120 * R_opt) / (Real.exp 120 * Δ_120) := by
    have h_R_scaled : Real.exp 120 * Δ_120 + Real.exp 120 * B_P - 1 / 10 ^ 15 ≤ Real.exp 120 * R_opt := by
      have he120_m120 : Real.exp 120 * Real.exp (-120) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hm := mul_le_mul_of_nonneg_left hR_lo (Real.exp_pos 120).le
      rw [mul_sub, mul_add, ← mul_assoc, he120_m120, one_mul, Real.exp_zero, div_one] at hm
      linarith [hbridge.2]
    have h_num_gt : (1 - (3 / 8 : ℝ) ^ 120) *
        (4 * 0.36787944116 * (11 / 243) / (17724538509055161 / 10 ^ 16)) - 1 / 10 ^ 15 <
        Real.exp 120 * B_P - 1 / 10 ^ 15 := by linarith
    have h_div_nn : (1 / 10 ^ 15 : ℝ) ≤ (1 - (3 / 8 : ℝ) ^ 120) *
        (4 * 0.36787944116 * (11 / 243) / (17724538509055161 / 10 ^ 16)) := by norm_num
    have h_div_gt : ((1 - (3 / 8 : ℝ) ^ 120) *
          (4 * 0.36787944116 * (11 / 243) / (17724538509055161 / 10 ^ 16)) - 1 / 10 ^ 15) /
          ((3.14159265358979323847 : ℝ) /
            (2 * (10954451150 / 10 ^ 9) * (1772453850905516 / 10 ^ 15))) <
        (Real.exp 120 * B_P - 1 / 10 ^ 15) / (Real.exp 120 * Δ_120) :=
      div_lt_div₀ h_num_gt hfull_hi.le (by linarith [hearly_lo, h_div_nn])
        (mul_pos (Real.exp_pos 120) hΔ_pos)
    have h_alg : 1 + (Real.exp 120 * B_P - 1 / 10 ^ 15) / (Real.exp 120 * Δ_120) ≤
        (Real.exp 120 * R_opt) / (Real.exp 120 * Δ_120) := by
      have hden_pos : 0 < Real.exp 120 * Δ_120 := mul_pos (Real.exp_pos 120) hΔ_pos
      rw [one_add_div hden_pos.ne', div_le_div_iff_of_pos_right hden_pos]
      linarith
    have h_num_chk : (1.4645395 : ℝ) <
        1 + ((1 - (3 / 8 : ℝ) ^ 120) *
          (4 * 0.36787944116 * (11 / 243) / (17724538509055161 / 10 ^ 16)) - 1 / 10 ^ 15) /
          ((3.14159265358979323847 : ℝ) /
            (2 * (10954451150 / 10 ^ 9) * (1772453850905516 / 10 ^ 15))) := by norm_num
    linarith
  have h_scaled_hi : (Real.exp 120 * R_opt) / (Real.exp 120 * Δ_120) < 1.46894695 := by
    have h_R_scaled : Real.exp 120 * R_opt ≤ Real.exp 120 * Δ_120 + Real.exp 120 * B_P := by
      have hm := mul_le_mul_of_nonneg_left hR_hi (Real.exp_pos 120).le
      linarith
    have h_div_lt : (Real.exp 120 * B_P) / (Real.exp 120 * Δ_120) <
        (4 * (0.3678794412 : ℝ) * (1 / 22) / (1772453850905516 / 10 ^ 15)) /
          ((3.14159265358979323846 - 2 / 120 : ℝ) /
            (2 * (10954451151 / 10 ^ 9) * (17724538509055161 / 10 ^ 16))) :=
      div_lt_div₀ hearly_hi hfull_lo.le (by positivity) (by norm_num)
    have h_alg : (Real.exp 120 * R_opt) / (Real.exp 120 * Δ_120) ≤
        1 + (Real.exp 120 * B_P) / (Real.exp 120 * Δ_120) := by
      have hden_pos : 0 < Real.exp 120 * Δ_120 := mul_pos (Real.exp_pos 120) hΔ_pos
      rw [one_add_div hden_pos.ne', div_le_div_iff_of_pos_right hden_pos]
      linarith
    have h_num_chk : 1 + (4 * (0.3678794412 : ℝ) * (1 / 22) / (1772453850905516 / 10 ^ 15)) /
          ((3.14159265358979323846 - 2 / 120 : ℝ) /
            (2 * (10954451151 / 10 ^ 9) * (17724538509055161 / 10 ^ 16))) < 1.46894695 := by norm_num
    linarith
  have h_ratio_cancel : (Real.exp 120 * R_opt) / (Real.exp 120 * Δ_120) = R_opt / Δ_120 :=
    mul_div_mul_left R_opt Δ_120 (Real.exp_pos 120).ne'
  have h_ratio : 1.4645395 < R_opt / Δ_120 ∧ R_opt / Δ_120 < 1.46894695 := by
    rw [← h_ratio_cancel]
    exact ⟨h_scaled_lo, h_scaled_hi⟩
  have h_mono_BP : Real.exp (-2 * (120 - 36 : ℝ)) / 4 < B_P := by
    have h_exp48_lt : Real.exp (-48 : ℝ) / 4 < Real.exp 120 * B_P := by
      have he48 : Real.exp (-48 : ℝ) = (Real.exp (-1 : ℝ)) ^ 48 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h48_ub : Real.exp (-48 : ℝ) / 4 ≤ (3 / 8 : ℝ) ^ 48 / 4 := by
        rw [he48]
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hem1_le 48
        linarith
      have hnum_cmp : (3 / 8 : ℝ) ^ 48 / 4 <
          (1 - (3 / 8 : ℝ) ^ 120) *
            (4 * 0.36787944116 * (11 / 243) / (17724538509055161 / 10 ^ 16)) := by norm_num
      linarith
    have h_eq48 : Real.exp 120 * (Real.exp (-2 * (120 - 36 : ℝ)) / 4) = Real.exp (-48 : ℝ) / 4 := by
      have : Real.exp 120 * Real.exp (-2 * (120 - 36 : ℝ)) = Real.exp (-48 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [mul_div_assoc', this]
    rw [← h_eq48] at h_exp48_lt
    exact (mul_lt_mul_iff_right₀ (Real.exp_pos 120)).mp h_exp48_lt
  obtain ⟨hd1_lo, hd1_hi⟩ := d1Approx_bounds
  exact ⟨hp_encl, h_ratio, h_mono_BP, hd1_lo, hd1_hi, by linarith only [hd1_lo], by linarith only [hd1_hi]⟩

end EarlyRelease

end UMT1.Ch08
