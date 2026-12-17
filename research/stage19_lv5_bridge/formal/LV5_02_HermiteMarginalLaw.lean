import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# EM-FloatFormer Stage 19 LV5 Bridge: Hermite-Root Second-Order Marginal Law

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of the core mathematical engine
of Round 8 `intervention/MARGINALS.md` (*Exact finite-marginal synthesis: a Hermite-root
second-order law*, Theorem L + Section 3 witness converse + Section 4 halfspace strict positivity +
Section 6 logarithmic remainder for `k ≤ 2`), compiled with `-DwarningAsError=true` and audited
strictly against `{propext, Classical.choice, Quot.sound}`.

## Contents
1. **Exact Standard Gaussian Moment Functional & All-Order Probabilists' Hermite Orthogonality**:
   - `gaussMoment`, `gaussE`, `He`
   - `gaussMoment_odd`, `gaussMoment_even`, `gaussE_linear`, `gaussE_stein`
   - `he_deriv`, `he_natDegree_and_leadingCoeff`, `gaussE_mul_He_succ`, `gaussE_orthog_lt_degree`
   - `he_orthog_lower`, `he_norm_sq`, `gaussE_sq_pos`
2. **Closed Forms & Exact Largest Roots for `j = 1, 2, 3, 4` (`k = 1..8`)**:
   - `he_closed_forms`, `he_largest_root_j1`, `he_largest_root_j2`, `he_largest_root_j3`,
     `he_largest_root_j4`, `hermite_roots_strict_mono`
3. **Exact Gauss-Hermite Quadrature & Halfspace Strict Positivity (Section 4)**:
   - `gauss_hermite_quad_j1`, `gauss_hermite_quad_j1_deg2`
   - `gauss_hermite_quad_j2`, `gauss_hermite_quad_j2_deg4`
   - `gauss_hermite_quad_j3`, `gauss_hermite_quad_j3_deg6`
   - `halfspace_pos_j1`, `halfspace_pos_j2`, `halfspace_pos_j3`
4. **Converse Witness Polynomial, Moment-Matching Tail Bound & Counting Bridge (Section 3)**:
   - `witness_gaussE_pos`, `witness_nonpos_left`, `he_largest_root_quotients`
   - `moment_matching_poly_eq`, `moment_matching_tail_lower`, `hermite_converse_tail_bound`
   - `counting_converse_bridge`, `counting_converse_bridge_pow2`
5. **Section 6 `k ≤ 2` Oriented Asymmetric-Step Covariance Matching & KL Cancellation**:
   - `asymmetric_step_valid_probs`, `asymmetric_step_zero_mean`, `asymmetric_step_exact_variance`
   - `asymmetric_step_kl_cancel`, `asymmetric_step_expected_kl_bound`
-/

namespace Stage19LV5.HermiteMarginal

open Polynomial
open scoped BigOperators Classical

/-! ## Section 1: Exact Standard Gaussian Moment Functional & Probabilists' Hermite Polynomials -/

/-- Odd double factorial `(2k - 1)!!`, with `(-1)!! = 1`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDoubleFact k

/-- Exact `n`-th moment `𝔼[Z^n]` of `Z ~ N(0, 1)`: `1, 0, 1, 0, 3, 0, 15, ...`. -/
def gaussMoment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℝ) * gaussMoment n

/-- Exact standard Gaussian expectation functional on `ℝ[X]`, defined directly from
the exact standard Gaussian moment sequence without measure-theoretic overhead. -/
noncomputable def gaussE (p : Polynomial ℝ) : ℝ :=
  p.sum fun k c => c * gaussMoment k

/-- Probabilists' Hermite polynomials `He_n(x)` defined by `He_0 = 1`, `He_1 = X`, and
`He_{n+2} = X · He_{n+1} - (n + 1) · He_n`. -/
noncomputable def He : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | n + 2 => X * He (n + 1) - C ((n + 1 : ℕ) : ℝ) * He n

private lemma gaussE_zero : gaussE 0 = 0 := by
  simp [gaussE]

private lemma gaussE_add (p q : Polynomial ℝ) : gaussE (p + q) = gaussE p + gaussE q := by
  unfold gaussE
  rw [Polynomial.sum_add_index]
  · intro _; simp
  · intro _ _ _; ring

private lemma gaussE_neg (p : Polynomial ℝ) : gaussE (-p) = -gaussE p := by
  have h := gaussE_add p (-p)
  rw [add_neg_cancel, gaussE_zero] at h
  linarith

private lemma gaussE_sub (p q : Polynomial ℝ) : gaussE (p - q) = gaussE p - gaussE q := by
  rw [sub_eq_add_neg, gaussE_add, gaussE_neg, ← sub_eq_add_neg]

private lemma gaussE_monomial (n : ℕ) (a : ℝ) : gaussE (monomial n a) = a * gaussMoment n := by
  unfold gaussE
  rw [Polynomial.sum_monomial_index]
  simp

private lemma gaussE_C_mul (a : ℝ) (p : Polynomial ℝ) : gaussE (C a * p) = a * gaussE p := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    rw [mul_add, gaussE_add, hp, hq, gaussE_add]
    ring
  · intro n b
    rw [Polynomial.C_mul_monomial, gaussE_monomial, gaussE_monomial]
    ring

private lemma gaussE_one : gaussE 1 = 1 := by
  have h : (1 : Polynomial ℝ) = monomial 0 1 := by simp
  rw [h, gaussE_monomial]
  simp [gaussMoment]

private lemma gaussE_C (a : ℝ) : gaussE (C a) = a := by
  have h : C a = C a * 1 := by ring
  rw [h, gaussE_C_mul, gaussE_one, mul_one]

private lemma gaussE_eq_sum_range {p : Polynomial ℝ} {d : ℕ} (hd : p.natDegree ≤ d) :
    gaussE p = ∑ k ∈ Finset.range (d + 1), p.coeff k * gaussMoment k := by
  unfold gaussE Polynomial.sum
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    omega
  · intro k _ hk
    have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    dsimp only
    rw [h0, zero_mul]

private lemma eval_eq_sum_range_le {p : Polynomial ℝ} {d : ℕ} (hd : p.natDegree ≤ d) (x : ℝ) :
    p.eval x = ∑ k ∈ Finset.range (d + 1), p.coeff k * x ^ k := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    omega
  · intro k _ hk
    have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0, zero_mul]

private lemma coeff_eq_zero_of_lt {p : Polynomial ℝ} {d k : ℕ}
    (hd : p.natDegree ≤ d) (hk : d < k) : p.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hk)

/-- All odd moments of `N(0, 1)` vanish identically. -/
theorem gaussMoment_odd (k : ℕ) : gaussMoment (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h, gaussMoment, ih, mul_zero]

/-- All even moments of `N(0, 1)` equal the odd double factorial `(2k - 1)!!`. -/
theorem gaussMoment_even (k : ℕ) : gaussMoment (2 * k) = (oddDoubleFact k : ℝ) := by
  induction k with
  | zero => simp [gaussMoment, oddDoubleFact]
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h, gaussMoment, ih, oddDoubleFact]
    push_cast
    ring

/-- Linearity of the exact standard Gaussian functional `gaussE`. -/
theorem gaussE_linear (a b : ℝ) (p q : Polynomial ℝ) :
    gaussE (C a * p + C b * q) = a * gaussE p + b * gaussE q := by
  rw [gaussE_add, gaussE_C_mul, gaussE_C_mul]

/-- **Stein's Identity (Exact Gaussian Integration by Parts)**:
for every polynomial `p ∈ ℝ[X]`, `𝔼[Z · p(Z)] = 𝔼[p'(Z)]`. -/
theorem gaussE_stein (p : Polynomial ℝ) : gaussE (X * p) = gaussE (derivative p) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    rw [mul_add, gaussE_add, hp, hq, derivative_add, gaussE_add]
  · intro n a
    cases n with
    | zero =>
      have h1 : X * monomial 0 a = monomial 1 a := by
        rw [Polynomial.monomial_zero_left, ← Polynomial.C_mul_X_eq_monomial, mul_comm]
      have h2 : derivative (monomial 0 a) = 0 := by
        rw [Polynomial.monomial_zero_left, derivative_C]
      rw [h1, h2, gaussE_monomial, gaussE_zero]
      simp [gaussMoment]
    | succ m =>
      have h1 : X * monomial (m + 1) a = monomial (m + 2) a := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
        ring
      rw [h1, derivative_monomial_succ, gaussE_monomial, gaussE_monomial, gaussMoment]
      push_cast
      ring

private lemma he_deriv_pair (n : ℕ) :
    derivative (He (n + 1)) = C ((n + 1 : ℕ) : ℝ) * He n ∧
    derivative (He (n + 2)) = C ((n + 2 : ℕ) : ℝ) * He (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simp [He]
    · simp only [He, Nat.reduceAdd, Nat.cast_one, map_one, one_mul, Nat.cast_ofNat]
      rw [derivative_sub, derivative_mul, derivative_X, derivative_one, one_mul, mul_one, sub_zero]
      have h2 : (C (2 : ℝ)) * X = X + X := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
        ring
      exact h2.symm
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨ih2, ?_⟩
    have hrec : He (k + 3) = X * He (k + 2) - C ((k + 2 : ℕ) : ℝ) * He (k + 1) := rfl
    rw [hrec, derivative_sub, derivative_mul, derivative_X, one_mul,
      derivative_C_mul, ih2, ih1]
    have hrec2 : X * He (k + 1) - C ((k + 1 : ℕ) : ℝ) * He k = He (k + 2) := rfl
    have hcast : C ((k + 3 : ℕ) : ℝ) = 1 + C ((k + 2 : ℕ) : ℝ) := by
      have hnat : ((k + 3 : ℕ) : ℝ) = 1 + ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hnat, map_add, map_one]
    rw [hcast]
    calc He (k + 2) + X * (C ((k + 2 : ℕ) : ℝ) * He (k + 1)) -
          C ((k + 2 : ℕ) : ℝ) * (C ((k + 1 : ℕ) : ℝ) * He k)
        = He (k + 2) + C ((k + 2 : ℕ) : ℝ) *
            (X * He (k + 1) - C ((k + 1 : ℕ) : ℝ) * He k) := by ring
      _ = He (k + 2) + C ((k + 2 : ℕ) : ℝ) * He (k + 2) := by rw [hrec2]
      _ = (1 + C ((k + 2 : ℕ) : ℝ)) * He (k + 2) := by ring

/-- **Appell Derivative Law**: `He'_{n+1}(x) = (n + 1) · He_n(x)` for all `n ∈ ℕ`. -/
theorem he_deriv (n : ℕ) : derivative (He (n + 1)) = C ((n + 1 : ℕ) : ℝ) * He n :=
  (he_deriv_pair n).1

private lemma he_coeff_above_and_top :
    ∀ n : ℕ, (∀ k > n, (He n).coeff k = 0) ∧ (He n).coeff n = 1 := by
  intro n
  suffices h :
      ((∀ k > n, (He n).coeff k = 0) ∧ (He n).coeff n = 1) ∧
      ((∀ k > n + 1, (He (n + 1)).coeff k = 0) ∧ (He (n + 1)).coeff (n + 1) = 1) from h.1
  induction n with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro k hk
      simp [He, Polynomial.coeff_one, Nat.ne_of_gt hk]
    · simp [He]
    · intro k hk
      simp [He, Polynomial.coeff_X]
      omega
    · simp [He]
  | succ m ih =>
    rcases ih with ⟨⟨h0_above, _⟩, ⟨h1_above, h1_top⟩⟩
    refine ⟨⟨h1_above, h1_top⟩, ?_, ?_⟩
    · intro k hk
      have hrec : He (m + 2) = X * He (m + 1) - C ((m + 1 : ℕ) : ℝ) * He m := rfl
      rw [hrec, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => omega
      | succ k' =>
        rw [Polynomial.coeff_X_mul]
        have hk1 : k' > m + 1 := by omega
        have hk0 : k' + 1 > m := by omega
        rw [h1_above k' hk1, h0_above (k' + 1) hk0]
        ring
    · have hrec : He (m + 2) = X * He (m + 1) - C ((m + 1 : ℕ) : ℝ) * He m := rfl
      rw [hrec, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, h1_top,
        h0_above (m + 2) (by omega)]
      ring

private lemma natDegree_le_of_coeff_eq_zero {p : Polynomial ℝ} {n : ℕ}
    (h : ∀ k > n, p.coeff k = 0) : p.natDegree ≤ n := by
  by_cases hp : p = 0
  · simp [hp]
  · by_contra hgt
    have hlt : n < p.natDegree := lt_of_not_ge hgt
    exact Polynomial.leadingCoeff_ne_zero.mpr hp (h p.natDegree hlt)

/-- Every probabilists' Hermite polynomial `He_n` is monic of exact degree `n`. -/
theorem he_natDegree_and_leadingCoeff (n : ℕ) :
    (He n).natDegree = n ∧ (He n).coeff n = 1 := by
  rcases he_coeff_above_and_top n with ⟨habove, htop⟩
  refine ⟨?_, htop⟩
  apply le_antisymm
  · exact natDegree_le_of_coeff_eq_zero habove
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [htop]
    norm_num

private lemma he_ne_zero (n : ℕ) : He n ≠ 0 := by
  intro h0
  have htop := (he_natDegree_and_leadingCoeff n).2
  rw [h0, Polynomial.coeff_zero] at htop
  norm_num at htop

/-- **Hermite Raising Adjoint Identity**:
for every `p ∈ ℝ[X]` and `n ∈ ℕ`, `𝔼[p(Z) · He_{n+1}(Z)] = 𝔼[p'(Z) · He_n(Z)]`. -/
theorem gaussE_mul_He_succ (p : Polynomial ℝ) (n : ℕ) :
    gaussE (p * He (n + 1)) = gaussE (derivative p * He n) := by
  cases n with
  | zero =>
    have h1 : He 1 = X := rfl
    have h0 : He 0 = 1 := rfl
    rw [h1, h0, mul_one, mul_comm, gaussE_stein]
  | succ k =>
    have hrec : He (k + 2) = X * He (k + 1) - C ((k + 1 : ℕ) : ℝ) * He k := rfl
    have hmul :
        p * He (k + 2) = X * (p * He (k + 1)) - C ((k + 1 : ℕ) : ℝ) * (p * He k) := by
      rw [hrec]
      ring
    rw [hmul, gaussE_sub, gaussE_C_mul, gaussE_stein, derivative_mul, he_deriv k, gaussE_add]
    have hterm : p * (C ((k + 1 : ℕ) : ℝ) * He k) = C ((k + 1 : ℕ) : ℝ) * (p * He k) := by ring
    rw [hterm, gaussE_C_mul]
    ring

/-- Every polynomial of degree strictly less than `n` is orthogonal to `He_n` under `gaussE`. -/
theorem gaussE_orthog_lt_degree {p : Polynomial ℝ} {n : ℕ}
    (h : ∀ k ≥ n, p.coeff k = 0) : gaussE (p * He n) = 0 := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := by
      ext k
      exact h k (Nat.zero_le k)
    rw [hp0, zero_mul, gaussE_zero]
  | succ m ih =>
    rw [gaussE_mul_He_succ]
    apply ih
    intro k hk
    rw [Polynomial.coeff_derivative, h (k + 1) (by omega), zero_mul]

/-- **All-Order Hermite Orthogonality**: for all `m < n`, `𝔼[He_m(Z) · He_n(Z)] = 0`. -/
theorem he_orthog_lower {m n : ℕ} (hmn : m < n) : gaussE (He m * He n) = 0 := by
  apply gaussE_orthog_lt_degree
  intro k hk
  exact (he_coeff_above_and_top m).1 k (by omega)

/-- **Exact Squared Norm of `He_n`**: `𝔼[He_n(Z)²] = n! > 0` for all `n ∈ ℕ`. -/
theorem he_norm_sq (n : ℕ) :
    gaussE (He n * He n) = (Nat.factorial n : ℝ) ∧ 0 < gaussE (He n * He n) := by
  have heq : gaussE (He n * He n) = (Nat.factorial n : ℝ) := by
    induction n with
    | zero =>
      simp only [He, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact gaussE_one
    | succ k ih =>
      rw [gaussE_mul_He_succ, he_deriv k, mul_assoc, gaussE_C_mul, ih, Nat.factorial_succ]
      push_cast
      ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Nat.cast_pos.mpr (Nat.factorial_pos n)

private lemma gaussE_sq_nonneg_of_deg_le :
    ∀ d : ℕ, ∀ q : Polynomial ℝ, (∀ k > d, q.coeff k = 0) → 0 ≤ gaussE (q ^ 2) := by
  intro d
  induction d with
  | zero =>
    intro q hq
    have hqC : q = C (q.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k' =>
        rw [Polynomial.coeff_C_succ]
        exact hq (k' + 1) (Nat.succ_pos k')
    rw [hqC, sq, ← map_mul, gaussE_C]
    exact mul_self_nonneg (q.coeff 0)
  | succ m ih =>
    intro q hq
    set a : ℝ := q.coeff (m + 1)
    set r : Polynomial ℝ := q - C a * He (m + 1)
    have hr_deg : ∀ k > m, r.coeff k = 0 := by
      intro k hk
      dsimp only [r]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkm : k = m + 1
      · subst hkm
        rw [(he_natDegree_and_leadingCoeff (m + 1)).2]
        dsimp only [a]
        ring
      · have hgt : k > m + 1 := by omega
        rw [hq k hgt, (he_coeff_above_and_top (m + 1)).1 k hgt]
        ring
    have hdecomp : q = C a * He (m + 1) + r := by dsimp only [r]; ring
    have hsq_exp :
        q ^ 2 = C (a ^ 2) * (He (m + 1) * He (m + 1)) +
          C (2 * a) * (r * He (m + 1)) + r ^ 2 := by
      rw [hdecomp]
      have h1 : C (a ^ 2) = C a * C a := by rw [sq, map_mul]
      have h2 : C (2 * a) = C 2 * C a := by rw [map_mul]
      have hC2 : C (2 : ℝ) = (2 : Polynomial ℝ) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
      rw [h1, h2, hC2]
      ring
    have horth : gaussE (r * He (m + 1)) = 0 :=
      gaussE_orthog_lt_degree (fun k hk => hr_deg k (by omega))
    have hnorm : 0 < gaussE (He (m + 1) * He (m + 1)) := (he_norm_sq (m + 1)).2
    have hr_nonneg : 0 ≤ gaussE (r ^ 2) := ih r hr_deg
    rw [hsq_exp, gaussE_add, gaussE_add, gaussE_C_mul, gaussE_C_mul, horth, mul_zero, add_zero]
    have ha_term : 0 ≤ a ^ 2 * gaussE (He (m + 1) * He (m + 1)) :=
      mul_nonneg (sq_nonneg a) (le_of_lt hnorm)
    linarith

/-- **Strict Positivity of the Gaussian Gram Form**:
for every nonzero polynomial `q ∈ ℝ[X]`, `𝔼[q(Z)²] > 0`. -/
theorem gaussE_sq_pos {q : Polynomial ℝ} (hq : q ≠ 0) : 0 < gaussE (q ^ 2) := by
  set d : ℕ := q.natDegree
  set a : ℝ := q.coeff d
  have ha_ne : a ≠ 0 := by
    dsimp only [a, d]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq
  set r : Polynomial ℝ := q - C a * He d
  have hr_deg : ∀ k ≥ d, r.coeff k = 0 := by
    intro k hk
    dsimp only [r]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hkd : k = d
    · subst hkd
      rw [(he_natDegree_and_leadingCoeff d).2]
      dsimp only [a]
      ring
    · have hgt : d < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, (he_coeff_above_and_top d).1 k hgt]
      ring
  have hdecomp : q = C a * He d + r := by dsimp only [r]; ring
  have hsq_exp : q ^ 2 = C (a ^ 2) * (He d * He d) + C (2 * a) * (r * He d) + r ^ 2 := by
    rw [hdecomp]
    have h1 : C (a ^ 2) = C a * C a := by rw [sq, map_mul]
    have h2 : C (2 * a) = C 2 * C a := by rw [map_mul]
    have hC2 : C (2 : ℝ) = (2 : Polynomial ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
    rw [h1, h2, hC2]
    ring
  have horth : gaussE (r * He d) = 0 := gaussE_orthog_lt_degree hr_deg
  have hnorm : 0 < gaussE (He d * He d) := (he_norm_sq d).2
  have hr_nonneg : 0 ≤ gaussE (r ^ 2) := by
    cases hd : d with
    | zero =>
      rw [hd] at hr_deg
      have hr0 : r = 0 := by
        ext k
        change r.coeff k = 0
        exact hr_deg k (Nat.zero_le k)
      rw [hr0, zero_pow (by norm_num), gaussE_zero]
    | succ m =>
      rw [hd] at hr_deg
      exact gaussE_sq_nonneg_of_deg_le m r (fun k hk => hr_deg k (by omega))
  rw [hsq_exp, gaussE_add, gaussE_add, gaussE_C_mul, gaussE_C_mul, horth, mul_zero, add_zero]
  have ha_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
  have hmain : 0 < a ^ 2 * gaussE (He d * He d) := mul_pos ha_pos hnorm
  linarith

/-! ## Section 2: Closed Forms & Exact Largest Roots for `j = 1, 2, 3, 4` (`k = 1..8`) -/

/-- Largest root of `He_1(x) = x` (`k = 1, 2` dispersion floor). -/
def r1 : ℝ := 0

/-- Largest root of `He_2(x) = x² - 1` (`k = 3, 4` dispersion floor). -/
def r2 : ℝ := 1

/-- Largest root of `He_3(x) = x³ - 3x` (`k = 5, 6` dispersion floor). -/
noncomputable def r3 : ℝ := Real.sqrt 3

/-- Largest root of `He_4(x) = x⁴ - 6x² + 3` (`k = 7, 8` dispersion floor). -/
noncomputable def r4 : ℝ := Real.sqrt (3 + Real.sqrt 6)

/-- Exact algebraic closed forms for `He_1, He_2, He_3, He_4`. -/
theorem he_closed_forms :
    He 1 = X ∧
    He 2 = X ^ 2 - 1 ∧
    He 3 = X ^ 3 - C 3 * X ∧
    He 4 = X ^ 4 - C 6 * X ^ 2 + C 3 := by
  have h1 : He 1 = X := rfl
  have h2 : He 2 = X ^ 2 - 1 := by
    change X * He 1 - C ((1 : ℕ) : ℝ) * He 0 = X ^ 2 - 1
    simp only [He, Nat.cast_one, map_one, one_mul]
    ring
  have h3 : He 3 = X ^ 3 - C 3 * X := by
    change X * He 2 - C ((2 : ℕ) : ℝ) * He 1 = X ^ 3 - C 3 * X
    rw [h2, h1]
    have hC3 : C (3 : ℝ) = C (2 : ℝ) + 1 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, map_add, map_one]
    simp only [Nat.cast_ofNat]
    rw [hC3]
    ring
  have h4 : He 4 = X ^ 4 - C 6 * X ^ 2 + C 3 := by
    change X * He 3 - C ((3 : ℕ) : ℝ) * He 2 = X ^ 4 - C 6 * X ^ 2 + C 3
    rw [h3, h2]
    have hC6 : C (6 : ℝ) = C (3 : ℝ) + C (3 : ℝ) := by
      rw [show (6 : ℝ) = 3 + 3 by norm_num, map_add]
    simp only [Nat.cast_ofNat]
    rw [hC6]
    ring
  exact ⟨h1, h2, h3, h4⟩

private lemma sqrt_lt_sqrt_of_lt_aux {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    Real.sqrt x < Real.sqrt y := by
  by_contra hle
  have hge : Real.sqrt y ≤ Real.sqrt x := le_of_not_gt hle
  have hy : 0 ≤ y := le_trans hx (le_of_lt h)
  have hsq : y ≤ x := by
    rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy]
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  linarith

/-- `r1 = 0` is the exact largest root of `He_1`. -/
theorem he_largest_root_j1 : (He 1).eval r1 = 0 ∧ ∀ x : ℝ, (He 1).eval x = 0 → x ≤ r1 := by
  rcases he_closed_forms with ⟨h1, _, _, _⟩
  rw [h1]
  constructor
  · simp [r1]
  · intro x hx
    simp only [eval_X] at hx
    linarith [hx, show r1 = 0 from rfl]

/-- `r2 = 1` is the exact largest root of `He_2`. -/
theorem he_largest_root_j2 : (He 2).eval r2 = 0 ∧ ∀ x : ℝ, (He 2).eval x = 0 → x ≤ r2 := by
  rcases he_closed_forms with ⟨_, h2, _, _⟩
  rw [h2]
  constructor
  · simp [r2]
  · intro x hx
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hx
    dsimp only [r2]
    nlinarith

/-- `r3 = √3` is the exact largest root of `He_3`. -/
theorem he_largest_root_j3 : (He 3).eval r3 = 0 ∧ ∀ x : ℝ, (He 3).eval x = 0 → x ≤ r3 := by
  rcases he_closed_forms with ⟨_, _, h3, _⟩
  rw [h3]
  have hr3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_nonneg : 0 ≤ r3 := Real.sqrt_nonneg 3
  constructor
  · simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    nlinarith [hr3_sq]
  · intro x hx
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X] at hx
    have hfac : x * (x ^ 2 - 3) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx0 | hxsq
    · linarith
    · nlinarith [hr3_sq, hr3_nonneg]

/-- `r4 = √(3 + √6)` is the exact largest root of `He_4`. -/
theorem he_largest_root_j4 : (He 4).eval r4 = 0 ∧ ∀ x : ℝ, (He 4).eval x = 0 → x ≤ r4 := by
  rcases he_closed_forms with ⟨_, _, _, h4⟩
  rw [h4]
  have h6_nonneg : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have h6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h36_nonneg : 0 ≤ 3 + Real.sqrt 6 := by linarith
  have hr4_sq : r4 ^ 2 = 3 + Real.sqrt 6 := Real.sq_sqrt h36_nonneg
  have hr4_nonneg : 0 ≤ r4 := Real.sqrt_nonneg _
  constructor
  · simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    nlinarith [hr4_sq, h6_sq]
  · intro x hx
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X] at hx
    have hsq_eq : (x ^ 2 - 3) ^ 2 = (Real.sqrt 6) ^ 2 := by nlinarith [h6_sq]
    have hx2_le : x ^ 2 ≤ 3 + Real.sqrt 6 := by nlinarith [h6_nonneg]
    have hx2_le_r4 : x ^ 2 ≤ r4 ^ 2 := by linarith [hr4_sq]
    nlinarith [hr4_nonneg]

/-- **Strict Dispersion Staircase (`k = 1..8`)**: `0 = r1 < r2 < r3 < r4`. -/
theorem hermite_roots_strict_mono : 0 = r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < r4 := by
  have h12 : r1 < r2 := by simp [r1, r2]
  have h23 : r2 < r3 := by
    dsimp only [r2, r3]
    calc (1 : ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
      _ < Real.sqrt 3 := sqrt_lt_sqrt_of_lt_aux (by norm_num) (by norm_num)
  have h34 : r3 < r4 := by
    dsimp only [r3, r4]
    have h6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    exact sqrt_lt_sqrt_of_lt_aux (by norm_num) (by linarith)
  exact ⟨rfl, h12, h23, h34⟩

/-! ## Section 3: Exact Gauss-Hermite Quadrature & Halfspace Strict Positivity (Section 4) -/

/-- Exact 1-point Gauss-Hermite quadrature with degree-2 remainder (`j = 1`, node `0`). -/
theorem gauss_hermite_quad_j1_deg2 {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) :
    gaussE p = p.eval 0 + p.coeff 2 := by
  rw [gaussE_eq_sum_range hp, eval_eq_sum_range_le hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gaussMoment]
  norm_num

/-- Exact 1-point Gauss-Hermite quadrature on polynomials of degree `≤ 1`. -/
theorem gauss_hermite_quad_j1 {p : Polynomial ℝ} (hp : p.natDegree ≤ 1) :
    gaussE p = p.eval 0 := by
  have h2 : p.natDegree ≤ 2 := le_trans hp (by norm_num)
  rw [gauss_hermite_quad_j1_deg2 h2, coeff_eq_zero_of_lt hp (by norm_num), add_zero]

/-- Exact 2-point Gauss-Hermite quadrature with degree-4 remainder (`j = 2`, nodes `±1`). -/
theorem gauss_hermite_quad_j2_deg4 {p : Polynomial ℝ} (hp : p.natDegree ≤ 4) :
    gaussE p = (1 / 2) * p.eval (-1) + (1 / 2) * p.eval 1 + 2 * p.coeff 4 := by
  rw [gaussE_eq_sum_range hp, eval_eq_sum_range_le hp, eval_eq_sum_range_le hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gaussMoment]
  norm_num
  ring

/-- Exact 2-point Gauss-Hermite quadrature on polynomials of degree `≤ 3`. -/
theorem gauss_hermite_quad_j2 {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) :
    gaussE p = (1 / 2) * p.eval (-1) + (1 / 2) * p.eval 1 := by
  have h4 : p.natDegree ≤ 4 := le_trans hp (by norm_num)
  rw [gauss_hermite_quad_j2_deg4 h4, coeff_eq_zero_of_lt hp (by norm_num), mul_zero, add_zero]

/-- Exact 3-point Gauss-Hermite quadrature with degree-6 remainder
(`j = 3`, nodes `-√3, 0, +√3`, weights `1/6, 2/3, 1/6`). -/
theorem gauss_hermite_quad_j3_deg6 {p : Polynomial ℝ} (hp : p.natDegree ≤ 6) :
    gaussE p =
      (1 / 6) * p.eval (-r3) + (2 / 3) * p.eval 0 + (1 / 6) * p.eval r3 + 6 * p.coeff 6 := by
  rw [gaussE_eq_sum_range hp, eval_eq_sum_range_le hp, eval_eq_sum_range_le hp,
    eval_eq_sum_range_le hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gaussMoment]
  have hr3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_4 : r3 ^ 4 = 9 := by
    calc r3 ^ 4 = (r3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hr3_sq]
      _ = 9 := by norm_num
  have hr3_6 : r3 ^ 6 = 27 := by
    calc r3 ^ 6 = (r3 ^ 2) ^ 3 := by ring
      _ = 3 ^ 3 := by rw [hr3_sq]
      _ = 27 := by norm_num
  have hneg_sq : (-r3) ^ 2 = 3 := by rw [neg_sq, hr3_sq]
  have hneg_4 : (-r3) ^ 4 = 9 := by
    calc (-r3) ^ 4 = ((-r3) ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hneg_sq]
      _ = 9 := by norm_num
  have hneg_6 : (-r3) ^ 6 = 27 := by
    calc (-r3) ^ 6 = ((-r3) ^ 2) ^ 3 := by ring
      _ = 3 ^ 3 := by rw [hneg_sq]
      _ = 27 := by norm_num
  have hneg_3 : (-r3) ^ 3 = -(r3 ^ 3) := by ring
  have hneg_5 : (-r3) ^ 5 = -(r3 ^ 5) := by ring
  rw [hneg_sq, hneg_3, hneg_4, hneg_5, hneg_6, hr3_sq, hr3_4, hr3_6]
  norm_num
  ring

/-- Exact 3-point Gauss-Hermite quadrature on polynomials of degree `≤ 5`. -/
theorem gauss_hermite_quad_j3 {p : Polynomial ℝ} (hp : p.natDegree ≤ 5) :
    gaussE p = (1 / 6) * p.eval (-r3) + (2 / 3) * p.eval 0 + (1 / 6) * p.eval r3 := by
  have h6 : p.natDegree ≤ 6 := le_trans hp (by norm_num)
  rw [gauss_hermite_quad_j3_deg6 h6, coeff_eq_zero_of_lt hp (by norm_num), mul_zero, add_zero]

private lemma even_top_coeff_nonneg {j : ℕ} (hj : 1 ≤ j) {b : ℝ} {g : Polynomial ℝ}
    (hdeg : g.natDegree ≤ 2 * j) (hnonneg : ∀ z : ℝ, z < b → 0 ≤ g.eval z) :
    0 ≤ g.coeff (2 * j) := by
  by_contra hlt
  have hneg : g.coeff (2 * j) < 0 := lt_of_not_ge hlt
  set a : ℝ := -g.coeff (2 * j)
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  set Csum : ℝ := ∑ k ∈ Finset.range (2 * j), |g.coeff k|
  have hCsum_nonneg : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set R : ℝ := max 1 (max (1 - b) (Csum / a + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRb : 1 - b ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRC : Csum / a + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have hz_lt : -R < b := by linarith
  have hgz : 0 ≤ g.eval (-R) := hnonneg (-R) hz_lt
  rw [eval_eq_sum_range_le hdeg, Finset.sum_range_succ] at hgz
  have heven_pow : (-R) ^ (2 * j) = R ^ (2 * j) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hlow_bound :
      |∑ k ∈ Finset.range (2 * j), g.coeff k * (-R) ^ k| ≤ Csum * R ^ (2 * j - 1) := by
    calc |∑ k ∈ Finset.range (2 * j), g.coeff k * (-R) ^ k|
        ≤ ∑ k ∈ Finset.range (2 * j), |g.coeff k * (-R) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 * j), |g.coeff k| * R ^ (2 * j - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos hRpos]
          have hkle : k ≤ 2 * j - 1 := by
            have hklt := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hkle) (abs_nonneg _)
      _ = Csum * R ^ (2 * j - 1) := by rw [← Finset.sum_mul]
  have hlow_le :
      ∑ k ∈ Finset.range (2 * j), g.coeff k * (-R) ^ k ≤ Csum * R ^ (2 * j - 1) :=
    le_trans (le_abs_self _) hlow_bound
  have hRpow : R ^ (2 * j) = R * R ^ (2 * j - 1) := by
    have h2j : 2 * j = (2 * j - 1) + 1 := by omega
    conv_lhs => rw [h2j, pow_succ']
  have hRpow_pos : 0 < R ^ (2 * j - 1) := pow_pos hRpos _
  have haR : Csum + a ≤ a * R := by
    have hmul : a * (Csum / a + 1) ≤ a * R := mul_le_mul_of_nonneg_left hRC (le_of_lt ha_pos)
    have hsimp : a * (Csum / a + 1) = Csum + a := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt ha_pos)]
    linarith
  have hdom : (Csum + a) * R ^ (2 * j - 1) ≤ a * R ^ (2 * j) := by
    rw [hRpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right haR (le_of_lt hRpow_pos)
  have htop_eq : g.coeff (2 * j) * (-R) ^ (2 * j) = -(a * R ^ (2 * j)) := by
    rw [heven_pow]
    dsimp only [a]
    ring
  have ha_pow_pos : 0 < a * R ^ (2 * j - 1) := mul_pos ha_pos hRpow_pos
  linarith

/-- **Halfspace Strict Positivity (`j = 1`, `b > r1 = 0`)**:
every nonzero polynomial `g` of degree `≤ 2` that is nonnegative on `(-∞, b)` has `𝔼[g(Z)] > 0`. -/
theorem halfspace_pos_j1 {b : ℝ} (hb : r1 < b) {g : Polynomial ℝ}
    (hg : g ≠ 0) (hdeg : g.natDegree ≤ 2)
    (hnonneg : ∀ z : ℝ, z < b → 0 ≤ g.eval z) : 0 < gaussE g := by
  rw [gauss_hermite_quad_j1_deg2 hdeg]
  have h0_lt : (0 : ℝ) < b := hb
  have hg0 : 0 ≤ g.eval 0 := hnonneg 0 h0_lt
  have ha2 : 0 ≤ g.coeff 2 := even_top_coeff_nonneg (j := 1) (le_refl 1) hdeg hnonneg
  by_contra hle
  have hsum_le : g.eval 0 + g.coeff 2 ≤ 0 := le_of_not_gt hle
  have hge0_eq : g.eval 0 = 0 := by linarith
  have ha2_eq : g.coeff 2 = 0 := by linarith
  have ha0_eq : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hge0_eq]
  have hgeval : ∀ z : ℝ, g.eval z = g.coeff 1 * z := by
    intro z
    rw [eval_eq_sum_range_le hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0_eq, ha2_eq]
    ring
  have hpos_pt : 0 ≤ g.coeff 1 * (b / 2) := by
    rw [← hgeval (b / 2)]
    exact hnonneg (b / 2) (by linarith)
  have hneg_pt : 0 ≤ g.coeff 1 * (-1) := by
    rw [← hgeval (-1)]
    exact hnonneg (-1) (by linarith)
  have ha1_eq : g.coeff 1 = 0 := by nlinarith
  apply hg
  ext k
  change g.coeff k = 0
  match k with
  | 0 => exact ha0_eq
  | 1 => exact ha1_eq
  | 2 => exact ha2_eq
  | k + 3 => exact coeff_eq_zero_of_lt hdeg (by omega)

/-- **Halfspace Strict Positivity (`j = 2`, `b > r2 = 1`)**:
every nonzero polynomial `g` of degree `≤ 4` that is nonnegative on `(-∞, b)` has `𝔼[g(Z)] > 0`. -/
theorem halfspace_pos_j2 {b : ℝ} (hb : r2 < b) {g : Polynomial ℝ}
    (hg : g ≠ 0) (hdeg : g.natDegree ≤ 4)
    (hnonneg : ∀ z : ℝ, z < b → 0 ≤ g.eval z) : 0 < gaussE g := by
  rw [gauss_hermite_quad_j2_deg4 hdeg]
  have h1_lt : (1 : ℝ) < b := hb
  have hgm1 : 0 ≤ g.eval (-1) := hnonneg (-1) (by linarith)
  have hgp1 : 0 ≤ g.eval 1 := hnonneg 1 h1_lt
  have ha4 : 0 ≤ g.coeff 4 := even_top_coeff_nonneg (j := 2) (by norm_num) hdeg hnonneg
  by_contra hle
  have hsum_le : (1 / 2) * g.eval (-1) + (1 / 2) * g.eval 1 + 2 * g.coeff 4 ≤ 0 :=
    le_of_not_gt hle
  have hgm1_eq : g.eval (-1) = 0 := by linarith
  have hgp1_eq : g.eval 1 = 0 := by linarith
  have ha4_eq : g.coeff 4 = 0 := by linarith
  have hgeval_raw : ∀ z : ℝ,
      g.eval z = g.coeff 0 + g.coeff 1 * z + g.coeff 2 * z ^ 2 + g.coeff 3 * z ^ 3 := by
    intro z
    rw [eval_eq_sum_range_le hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha4_eq]
    ring
  have hm1_rel : g.coeff 0 - g.coeff 1 + g.coeff 2 - g.coeff 3 = 0 := by
    have := hgeval_raw (-1)
    rw [hgm1_eq] at this
    linarith
  have hp1_rel : g.coeff 0 + g.coeff 1 + g.coeff 2 + g.coeff 3 = 0 := by
    have := hgeval_raw 1
    rw [hgp1_eq] at this
    linarith
  have ha0_rel : g.coeff 0 = -g.coeff 2 := by linarith
  have ha1_rel : g.coeff 1 = -g.coeff 3 := by linarith
  have hfact : ∀ z : ℝ, g.eval z = (z ^ 2 - 1) * (g.coeff 2 + g.coeff 3 * z) := by
    intro z
    rw [hgeval_raw z, ha0_rel, ha1_rel]
    ring
  have hpt_neg2 : 0 ≤ g.coeff 2 + g.coeff 3 * (-2) := by
    have h := hnonneg (-2) (by linarith)
    rw [hfact (-2)] at h
    nlinarith
  have hpt_zero : g.coeff 2 ≤ 0 := by
    have h := hnonneg 0 (by linarith)
    rw [hfact 0] at h
    nlinarith
  set z3 : ℝ := (1 + b) / 2
  have hz3_gt1 : 1 < z3 := by dsimp only [z3]; linarith
  have hz3_ltb : z3 < b := by dsimp only [z3]; linarith
  have hpt_z3 : 0 ≤ g.coeff 2 + g.coeff 3 * z3 := by
    have h := hnonneg z3 hz3_ltb
    rw [hfact z3] at h
    have hz3_sq : 0 < z3 ^ 2 - 1 := by nlinarith
    nlinarith
  have ha3_le : g.coeff 3 ≤ 0 := by linarith
  have ha2_eq : g.coeff 2 = 0 := by nlinarith
  have ha3_eq : g.coeff 3 = 0 := by nlinarith
  have ha0_eq : g.coeff 0 = 0 := by linarith
  have ha1_eq : g.coeff 1 = 0 := by linarith
  apply hg
  ext k
  change g.coeff k = 0
  match k with
  | 0 => exact ha0_eq
  | 1 => exact ha1_eq
  | 2 => exact ha2_eq
  | 3 => exact ha3_eq
  | 4 => exact ha4_eq
  | k + 5 => exact coeff_eq_zero_of_lt hdeg (by omega)

/-- **Halfspace Strict Positivity (`j = 3`, `b > r3 = √3`)**:
every nonzero polynomial `g` of degree `≤ 6` that is nonnegative on `(-∞, b)` has `𝔼[g(Z)] > 0`. -/
theorem halfspace_pos_j3 {b : ℝ} (hb : r3 < b) {g : Polynomial ℝ}
    (hg : g ≠ 0) (hdeg : g.natDegree ≤ 6)
    (hnonneg : ∀ z : ℝ, z < b → 0 ≤ g.eval z) : 0 < gaussE g := by
  rw [gauss_hermite_quad_j3_deg6 hdeg]
  have hr3_pos : 0 < r3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_gt1 : 1 < r3 := hermite_roots_strict_mono.2.2.1
  have hr3_lt2 : r3 < 2 := by
    dsimp only [r3]
    calc Real.sqrt 3 < Real.sqrt 4 := sqrt_lt_sqrt_of_lt_aux (by norm_num) (by norm_num)
      _ = Real.sqrt (2 ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hgm : 0 ≤ g.eval (-r3) := hnonneg (-r3) (by linarith)
  have hg0 : 0 ≤ g.eval 0 := hnonneg 0 (by linarith)
  have hgp : 0 ≤ g.eval r3 := hnonneg r3 hb
  have ha6 : 0 ≤ g.coeff 6 := even_top_coeff_nonneg (j := 3) (by norm_num) hdeg hnonneg
  by_contra hle
  have hsum_le :
      (1 / 6) * g.eval (-r3) + (2 / 3) * g.eval 0 + (1 / 6) * g.eval r3 + 6 * g.coeff 6 ≤ 0 :=
    le_of_not_gt hle
  have hgm_eq : g.eval (-r3) = 0 := by linarith
  have hg0_eq : g.eval 0 = 0 := by linarith
  have hgp_eq : g.eval r3 = 0 := by linarith
  have ha6_eq : g.coeff 6 = 0 := by linarith
  have ha0_eq : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hg0_eq]
  have hgeval_raw : ∀ z : ℝ,
      g.eval z = g.coeff 1 * z + g.coeff 2 * z ^ 2 + g.coeff 3 * z ^ 3 +
        g.coeff 4 * z ^ 4 + g.coeff 5 * z ^ 5 := by
    intro z
    rw [eval_eq_sum_range_le hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0_eq, ha6_eq]
    ring
  have hr3_3 : r3 ^ 3 = 3 * r3 := by nlinarith [hr3_sq]
  have hr3_4 : r3 ^ 4 = 9 := by nlinarith [hr3_sq]
  have hr3_5 : r3 ^ 5 = 9 * r3 := by nlinarith [hr3_4]
  have hp_eval :
      r3 * (g.coeff 1 + 3 * g.coeff 3 + 9 * g.coeff 5) +
        (3 * g.coeff 2 + 9 * g.coeff 4) = 0 := by
    have h := hgeval_raw r3
    rw [hgp_eq, hr3_sq, hr3_3, hr3_4, hr3_5] at h
    linarith
  have hm_eval :
      -(r3 * (g.coeff 1 + 3 * g.coeff 3 + 9 * g.coeff 5)) +
        (3 * g.coeff 2 + 9 * g.coeff 4) = 0 := by
    have h := hgeval_raw (-r3)
    have hneg2 : (-r3) ^ 2 = 3 := by rw [neg_sq, hr3_sq]
    have hneg3 : (-r3) ^ 3 = -(3 * r3) := by nlinarith [hr3_3]
    have hneg4 : (-r3) ^ 4 = 9 := by nlinarith [hneg2]
    have hneg5 : (-r3) ^ 5 = -(9 * r3) := by nlinarith [hneg4]
    rw [hgm_eq, hneg2, hneg3, hneg4, hneg5] at h
    linarith
  have ha2_rel : g.coeff 2 = -3 * g.coeff 4 := by linarith
  have hodd_zero : r3 * (g.coeff 1 + 3 * g.coeff 3 + 9 * g.coeff 5) = 0 := by linarith
  have ha1_rel : g.coeff 1 = -3 * g.coeff 3 - 9 * g.coeff 5 := by
    rcases mul_eq_zero.mp hodd_zero with hr0 | hlin
    · linarith
    · linarith
  set c0 : ℝ := g.coeff 3 + 3 * g.coeff 5
  set c1 : ℝ := g.coeff 4
  set c2 : ℝ := g.coeff 5
  let Q : ℝ → ℝ := fun z => c0 + c1 * z + c2 * z ^ 2
  have hfact : ∀ z : ℝ, g.eval z = z * (z ^ 2 - 3) * Q z := by
    intro z
    rw [hgeval_raw z, ha1_rel, ha2_rel]
    dsimp only [Q, c0, c1, c2]
    ring
  have hQ_neg2 : Q (-2) ≤ 0 := by
    have h := hnonneg (-2) (by linarith only [hr3_pos, hb])
    rw [hfact (-2)] at h
    linarith only [h]
  have hQ_neg1 : 0 ≤ Q (-1) := by
    have h := hnonneg (-1) (by linarith only [hr3_pos, hb])
    rw [hfact (-1)] at h
    linarith only [h]
  have hQ_pos1 : Q 1 ≤ 0 := by
    have h := hnonneg 1 (by linarith only [hr3_gt1, hb])
    rw [hfact 1] at h
    linarith only [h]
  set z4 : ℝ := (r3 + b) / 2
  have hz4_gtr3 : r3 < z4 := by dsimp only [z4]; linarith only [hb]
  have hz4_ltb : z4 < b := by dsimp only [z4]; linarith only [hb]
  have hz4_gt1 : 1 < z4 := by linarith only [hr3_gt1, hz4_gtr3]
  have hQ_z4 : 0 ≤ Q z4 := by
    have h := hnonneg z4 hz4_ltb
    rw [hfact z4] at h
    have hz4_pos : 0 < z4 := by linarith only [hr3_pos, hz4_gtr3]
    have hz4_sq_gt3 : 0 < z4 ^ 2 - 3 := by nlinarith only [hr3_sq, hr3_pos, hz4_gtr3]
    have hfac_pos : 0 < z4 * (z4 ^ 2 - 3) := mul_pos hz4_pos hz4_sq_gt3
    exact nonneg_of_mul_nonneg_right h hfac_pos
  have hdd1 : 2 * Q (-2) - 3 * Q (-1) + Q 1 = 6 * c2 := by
    dsimp only [Q]; ring
  have hc2_le : c2 ≤ 0 := by linarith only [hdd1, hQ_neg2, hQ_neg1, hQ_pos1]
  have hdd2 :
      (z4 - 1) * Q (-1) - (z4 + 1) * Q 1 + 2 * Q z4 =
        c2 * (2 * (z4 + 1) * (z4 - 1)) := by
    dsimp only [Q]; ring
  have hdd2_nonneg : 0 ≤ c2 * (2 * (z4 + 1) * (z4 - 1)) := by
    rw [← hdd2]
    nlinarith only [hz4_gt1, hQ_neg1, hQ_pos1, hQ_z4]
  have hdenom_pos : 0 < 2 * (z4 + 1) * (z4 - 1) := by nlinarith only [hz4_gt1]
  have hc2_ge : 0 ≤ c2 := nonneg_of_mul_nonneg_left hdd2_nonneg hdenom_pos
  have hc2_eq : c2 = 0 := le_antisymm hc2_le hc2_ge
  have hQ_neg1' : 0 ≤ c0 - c1 := by
    dsimp only [Q] at hQ_neg1
    rw [hc2_eq] at hQ_neg1
    linarith only [hQ_neg1]
  have hQ_pos1' : c0 + c1 ≤ 0 := by
    dsimp only [Q] at hQ_pos1
    rw [hc2_eq] at hQ_pos1
    linarith only [hQ_pos1]
  have hQ_z4' : 0 ≤ c0 + c1 * z4 := by
    dsimp only [Q] at hQ_z4
    rw [hc2_eq] at hQ_z4
    linarith only [hQ_z4]
  have hc1_le : c1 ≤ 0 := by linarith only [hQ_neg1', hQ_pos1']
  have hc1_ge : 0 ≤ c1 := by nlinarith only [hz4_gt1, hQ_pos1', hQ_z4']
  have hc1_eq : c1 = 0 := le_antisymm hc1_le hc1_ge
  have hc0_eq : c0 = 0 := by linarith only [hQ_neg1', hQ_pos1', hc1_eq]
  have ha5_eq : g.coeff 5 = 0 := hc2_eq
  have ha4_eq : g.coeff 4 = 0 := hc1_eq
  have ha3_eq : g.coeff 3 = 0 := by dsimp only [c0] at hc0_eq; linarith only [hc0_eq, ha5_eq]
  have ha2_eq : g.coeff 2 = 0 := by linarith only [ha2_rel, ha4_eq]
  have ha1_eq : g.coeff 1 = 0 := by linarith only [ha1_rel, ha3_eq, ha5_eq]
  apply hg
  ext k
  change g.coeff k = 0
  match k with
  | 0 => exact ha0_eq
  | 1 => exact ha1_eq
  | 2 => exact ha2_eq
  | 3 => exact ha3_eq
  | 4 => exact ha4_eq
  | 5 => exact ha5_eq
  | 6 => exact ha6_eq
  | k + 7 => exact coeff_eq_zero_of_lt hdeg (by omega)

/-! ## Section 4: Converse Witness Polynomial, Tail Lower Bound & Counting Bridge (Section 3) -/

/-- Converse witness polynomial `W_{r, η}(z) = (z - r + η) · T(z)²` associated with
a Hermite quotient `(X - r) · T = He_j`. -/
noncomputable def witnessPoly (T : Polynomial ℝ) (r η : ℝ) : Polynomial ℝ :=
  (X - C r + C η) * T ^ 2

/-- Explicit largest-root quotient `He_1 / (X - r1) = 1`. -/
noncomputable def T1 : Polynomial ℝ := 1

/-- Explicit largest-root quotient `He_2 / (X - r2) = X + 1`. -/
noncomputable def T2 : Polynomial ℝ := X + 1

/-- Explicit largest-root quotient `He_3 / (X - r3) = X² + √3 · X`. -/
noncomputable def T3 : Polynomial ℝ := X ^ 2 + C r3 * X

/-- Explicit largest-root quotient `He_4 / (X - r4)`. -/
noncomputable def T4 : Polynomial ℝ :=
  X ^ 3 + C r4 * X ^ 2 + C (r4 ^ 2 - 6) * X + C (r4 * (r4 ^ 2 - 6))

/-- **Exact Largest-Root Hermite Factorizations for `j = 1, 2, 3, 4`** (`k = 1..8`). -/
theorem he_largest_root_quotients :
    (X - C r1) * T1 = He 1 ∧
    (X - C r2) * T2 = He 2 ∧
    (X - C r3) * T3 = He 3 ∧
    (X - C r4) * T4 = He 4 := by
  rcases he_closed_forms with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, T1, r1, map_zero, sub_zero, mul_one]
  · rw [h2, T2, r2, map_one]
    ring
  · rw [h3, T3]
    have hr3_sq : C r3 * C r3 = C (3 : ℝ) := by
      rw [← map_mul, ← sq]
      dsimp only [r3]
      rw [Real.sq_sqrt (by norm_num)]
    calc (X - C r3) * (X ^ 2 + C r3 * X)
        = X ^ 3 - (C r3 * C r3) * X := by ring
      _ = X ^ 3 - C 3 * X := by rw [hr3_sq]
  · rw [h4, T4]
    have h6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h36_nonneg : 0 ≤ 3 + Real.sqrt 6 := by linarith [Real.sqrt_nonneg 6]
    have hr4_sq : r4 ^ 2 = 3 + Real.sqrt 6 := Real.sq_sqrt h36_nonneg
    have hroot : -(r4 ^ 2 * (r4 ^ 2 - 6)) = 3 := by nlinarith [hr4_sq, h6_sq]
    have hC1 : C (r4 ^ 2 - 6) - C r4 * C r4 = -C (6 : ℝ) := by
      rw [← map_mul, ← map_sub, ← map_neg]
      congr 1
      ring
    have hC2 : C (r4 * (r4 ^ 2 - 6)) - C r4 * C (r4 ^ 2 - 6) = 0 := by
      rw [← map_mul, sub_self]
    have hC3 : -(C r4 * C (r4 * (r4 ^ 2 - 6))) = C (3 : ℝ) := by
      rw [← map_mul, ← map_neg]
      congr 1
      linarith [show -(r4 * (r4 * (r4 ^ 2 - 6))) = -(r4 ^ 2 * (r4 ^ 2 - 6)) by ring, hroot]
    calc (X - C r4) * (X ^ 3 + C r4 * X ^ 2 + C (r4 ^ 2 - 6) * X + C (r4 * (r4 ^ 2 - 6)))
        = X ^ 4 + (C (r4 ^ 2 - 6) - C r4 * C r4) * X ^ 2 +
            (C (r4 * (r4 ^ 2 - 6)) - C r4 * C (r4 ^ 2 - 6)) * X +
            (-(C r4 * C (r4 * (r4 ^ 2 - 6)))) := by ring
      _ = X ^ 4 + (-C 6) * X ^ 2 + 0 * X + C 3 := by rw [hC1, hC2, hC3]
      _ = X ^ 4 - C 6 * X ^ 2 + C 3 := by ring

private lemma natDegree_X_sub_C_real (r : ℝ) : (X - C r).natDegree = 1 := by
  have hX : (X - C r).coeff 1 = 1 := by simp
  apply le_antisymm
  · apply natDegree_le_of_coeff_eq_zero
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    have hk1 : 1 ≠ k := by omega
    have hk0 : k ≠ 0 := by omega
    simp [hk1, hk0]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [hX]
    norm_num

private lemma X_sub_C_ne_zero_real (r : ℝ) : X - C r ≠ 0 := by
  intro h0
  have h1 : (X - C r).coeff 1 = 1 := by simp
  rw [h0, Polynomial.coeff_zero] at h1
  norm_num at h1

/-- **Witness Strict Positivity & Degree Bound**:
for ANY `j ≥ 1`, ANY root factorization `(X - r) · T = He_j`, and ANY `η > 0`:
1. `𝔼[W_{r,η}(Z)] = η · 𝔼[T(Z)²] > 0`, and
2. `deg(W_{r,η}) ≤ 2j - 1` (so matching `k = 2j - 1` or `2j` moments suffices). -/
theorem witness_gaussE_pos {j : ℕ} (hj : 1 ≤ j) {r η : ℝ} (hη : 0 < η)
    {T : Polynomial ℝ} (hfac : (X - C r) * T = He j) :
    gaussE (witnessPoly T r η) = η * gaussE (T ^ 2) ∧
    0 < gaussE (witnessPoly T r η) ∧
    (witnessPoly T r η).natDegree ≤ 2 * j - 1 := by
  have hT_ne : T ≠ 0 := by
    intro hT0
    rw [hT0, mul_zero] at hfac
    exact he_ne_zero j hfac.symm
  have hlin_ne : X - C r ≠ 0 := X_sub_C_ne_zero_real r
  have hT_deg : T.natDegree = j - 1 := by
    have hmul := Polynomial.natDegree_mul hlin_ne hT_ne
    rw [hfac, (he_natDegree_and_leadingCoeff j).1, natDegree_X_sub_C_real r] at hmul
    omega
  have hdecomp : witnessPoly T r η = T * He j + C η * T ^ 2 := by
    unfold witnessPoly
    calc (X - C r + C η) * T ^ 2
        = T * ((X - C r) * T) + C η * T ^ 2 := by ring
      _ = T * He j + C η * T ^ 2 := by rw [hfac]
  have horth : gaussE (T * He j) = 0 := by
    apply gaussE_orthog_lt_degree
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have heq : gaussE (witnessPoly T r η) = η * gaussE (T ^ 2) := by
    rw [hdecomp, gaussE_add, horth, zero_add, gaussE_C_mul]
  have hpos : 0 < gaussE (witnessPoly T r η) := by
    rw [heq]
    exact mul_pos hη (gaussE_sq_pos hT_ne)
  have hdeg : (witnessPoly T r η).natDegree ≤ 2 * j - 1 := by
    unfold witnessPoly
    have hlin2 : (X - C r + C η).natDegree ≤ 1 := by
      have hrew : X - C r + C η = X - C (r - η) := by
        rw [map_sub]; ring
      rw [hrew, natDegree_X_sub_C_real (r - η)]
    have hT2 : (T ^ 2).natDegree ≤ 2 * (j - 1) := by
      rw [sq, Polynomial.natDegree_mul hT_ne hT_ne, hT_deg]
      omega
    have hprod : ((X - C r + C η) * T ^ 2).natDegree ≤ (X - C r + C η).natDegree + (T ^ 2).natDegree :=
      Polynomial.natDegree_mul_le
    omega
  exact ⟨heq, hpos, hdeg⟩

/-- **Left-Halfline Nonpositivity of Witness Polynomial**:
`W_{r, η}(z) ≤ 0` for all `z ≤ r - η`. -/
theorem witness_nonpos_left (T : Polynomial ℝ) (r η z : ℝ) (hz : z ≤ r - η) :
    (witnessPoly T r η).eval z ≤ 0 := by
  unfold witnessPoly
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_pow]
  have hlin : z - r + η ≤ 0 := by linarith
  have hsq : 0 ≤ (T.eval z) ^ 2 := sq_nonneg _
  nlinarith

/-- **Exact Polynomial Expectation Under Moment Matching**:
any finite-support weighted measure matching the first `d` Gaussian moments integrates every
polynomial `P` of degree `≤ d` identically to `gaussE P`. -/
theorem moment_matching_poly_eq {ι : Type*} (s : Finset ι) (w Z : ι → ℝ) (d : ℕ)
    (hmatch : ∀ m ≤ d, (∑ a ∈ s, w a * (Z a) ^ m) = gaussMoment m)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d) :
    (∑ a ∈ s, w a * P.eval (Z a)) = gaussE P := by
  rw [gaussE_eq_sum_range hdeg]
  calc ∑ a ∈ s, w a * P.eval (Z a)
      = ∑ a ∈ s, ∑ m ∈ Finset.range (d + 1), w a * (P.coeff m * (Z a) ^ m) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [eval_eq_sum_range_le hdeg, Finset.mul_sum]
    _ = ∑ m ∈ Finset.range (d + 1), ∑ a ∈ s, w a * (P.coeff m * (Z a) ^ m) :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.range (d + 1), P.coeff m * (∑ a ∈ s, w a * (Z a) ^ m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ m ∈ Finset.range (d + 1), P.coeff m * gaussMoment m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmd : m ≤ d := by
          have := Finset.mem_range.mp hm
          omega
        rw [hmatch m hmd]

/-- **Universal Finite-Support Tail Probability Lower Bound**:
if `∑ w_a P(Z_a) ≥ c`, `P(z) ≤ 0` for `z ≤ τ`, and `P(Z_a) ≤ M` (`M > 0`) on support,
then `Pr(Z > τ) = ∑_{Z_a > τ} w_a ≥ c / M`. -/
theorem moment_matching_tail_lower {ι : Type*} (s : Finset ι) (w Z : ι → ℝ)
    (P : Polynomial ℝ) (τ c M : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hM : 0 < M)
    (hexp : c ≤ ∑ a ∈ s, w a * P.eval (Z a))
    (hleft : ∀ a ∈ s, Z a ≤ τ → P.eval (Z a) ≤ 0)
    (hbound : ∀ a ∈ s, P.eval (Z a) ≤ M) :
    c / M ≤ ∑ a ∈ s.filter (fun a => τ < Z a), w a := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not s (fun a => τ < Z a) (fun a => w a * P.eval (Z a))).symm
  have hnonpos_left :
      ∑ a ∈ s.filter (fun a => ¬(τ < Z a)), w a * P.eval (Z a) ≤ 0 := by
    refine Finset.sum_nonpos fun a ha => ?_
    rcases Finset.mem_filter.mp ha with ⟨has, hnot⟩
    have hle : Z a ≤ τ := le_of_not_gt hnot
    exact mul_nonpos_of_nonneg_of_nonpos (hw a has) (hleft a has hle)
  have hupper_right :
      ∑ a ∈ s.filter (fun a => τ < Z a), w a * P.eval (Z a) ≤
        M * ∑ a ∈ s.filter (fun a => τ < Z a), w a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rcases Finset.mem_filter.mp ha with ⟨has, _⟩
    have h1 : w a * P.eval (Z a) ≤ w a * M :=
      mul_le_mul_of_nonneg_left (hbound a has) (hw a has)
    linarith
  have hmain : c ≤ M * ∑ a ∈ s.filter (fun a => τ < Z a), w a := by linarith
  rw [div_le_iff₀ hM]
  linarith

/-- **End-to-End Theorem L Moment-Matching Converse Tail Bound**:
any nonnegative discrete distribution matching the first `2j - 1` Gaussian moments (`k = 2j - 1`
or `2j`) MUST place strictly positive tail mass `(η · 𝔼[T²]) / M` strictly above `r - η`
for every Hermite root `r` of `He_j`. -/
theorem hermite_converse_tail_bound {ι : Type*} (s : Finset ι) (w Z : ι → ℝ)
    {j : ℕ} (hj : 1 ≤ j) {r η M : ℝ} (hη : 0 < η) (hM : 0 < M)
    {T : Polynomial ℝ} (hfac : (X - C r) * T = He j)
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hmatch : ∀ m ≤ 2 * j - 1, (∑ a ∈ s, w a * (Z a) ^ m) = gaussMoment m)
    (hbound : ∀ a ∈ s, (witnessPoly T r η).eval (Z a) ≤ M) :
    (η * gaussE (T ^ 2)) / M ≤ ∑ a ∈ s.filter (fun a => r - η < Z a), w a ∧
    0 < (η * gaussE (T ^ 2)) / M := by
  rcases witness_gaussE_pos hj hη hfac with ⟨heq, hpos, hdeg⟩
  have hexp : η * gaussE (T ^ 2) ≤ ∑ a ∈ s, w a * (witnessPoly T r η).eval (Z a) := by
    rw [moment_matching_poly_eq s w Z (2 * j - 1) hmatch (witnessPoly T r η) hdeg, heq]
  have htail := moment_matching_tail_lower s w Z (witnessPoly T r η) (r - η)
    (η * gaussE (T ^ 2)) M hw hM hexp
    (fun a _ hz => witness_nonpos_left T r η (Z a) hz) hbound
  refine ⟨htail, ?_⟩
  rw [← heq]
  exact div_pos hpos hM

/-- **Likelihood-Ratio Counting Converse Bridge**:
combining a tail lower bound `p_tail ≤ Pr(S ≥ s)` with a union/likelihood upper bound
`Pr(S ≥ s) ≤ numLabels · polyFactor · exp2s⁻¹` forces exponential label multiplicity
`numLabels ≥ (p_tail / polyFactor) · exp2s`. -/
theorem counting_converse_bridge {probTail p_tail numLabels polyFactor exp2s : ℝ}
    (hp : 0 < p_tail) (hpoly : 0 < polyFactor) (hexp : 0 < exp2s)
    (hlower : p_tail ≤ probTail)
    (hupper : probTail ≤ numLabels * polyFactor * exp2s⁻¹) :
    (p_tail / polyFactor) * exp2s ≤ numLabels ∧ 0 < (p_tail / polyFactor) * exp2s := by
  have hchain : p_tail ≤ numLabels * polyFactor * exp2s⁻¹ := le_trans hlower hupper
  have hmul_exp : p_tail * exp2s ≤ numLabels * polyFactor := by
    have h1 : p_tail * exp2s ≤ (numLabels * polyFactor * exp2s⁻¹) * exp2s :=
      mul_le_mul_of_nonneg_right hchain (le_of_lt hexp)
    have hcancel : (numLabels * polyFactor * exp2s⁻¹) * exp2s = numLabels * polyFactor := by
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp), mul_one]
    linarith
  have hdiv : (p_tail / polyFactor) * exp2s ≤ numLabels := by
    rw [show (p_tail / polyFactor) * exp2s = (p_tail * exp2s) / polyFactor by ring]
    exact (div_le_iff₀ hpoly).mpr hmul_exp
  exact ⟨hdiv, mul_pos (div_pos hp hpoly) hexp⟩

/-- **Integer-Threshold Specialization of the Counting Converse Bridge** (`exp2s = 2^s`). -/
theorem counting_converse_bridge_pow2 {probTail p_tail numLabels polyFactor : ℝ} {s : ℕ}
    (hp : 0 < p_tail) (hpoly : 0 < polyFactor)
    (hlower : p_tail ≤ probTail)
    (hupper : probTail ≤ numLabels * polyFactor / (2 : ℝ) ^ s) :
    (p_tail / polyFactor) * (2 : ℝ) ^ s ≤ numLabels := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hupper' : probTail ≤ numLabels * polyFactor * ((2 : ℝ) ^ s)⁻¹ := by
    simpa [div_eq_mul_inv] using hupper
  exact (counting_converse_bridge hp hpoly h2pos hlower hupper').1

/-! ## Section 5: Section 6 `k ≤ 2` Oriented Asymmetric-Step Covariance Matching & KL Bound -/

/-- Total active jump probability `p_pair = w / (u · v0)`. -/
noncomputable def asymPairProb (w u v0 : ℝ) : ℝ :=
  w / (u * v0)

/-- Probability of the large oriented forward jump `+u`: `p_+ = p_pair · v0 / (u + v0)`. -/
noncomputable def asymPosProb (w u v0 : ℝ) : ℝ :=
  asymPairProb w u v0 * v0 / (u + v0)

/-- Probability of the small backward counterbalance jump `-v0`: `p_- = p_pair · u / (u + v0)`. -/
noncomputable def asymNegProb (w u v0 : ℝ) : ℝ :=
  asymPairProb w u v0 * u / (u + v0)

/-- Probability of staying at `0`: `p_0 = 1 - p_pair`. -/
noncomputable def asymZeroProb (w u v0 : ℝ) : ℝ :=
  1 - asymPairProb w u v0

/-- **Validity of the Three-Point Oriented Perturbation Law**:
when `0 ≤ w ≤ u · v0` and `u, v0 > 0`, all three branch probabilities are nonnegative and sum to `1`. -/
theorem asymmetric_step_valid_probs {w u v0 : ℝ}
    (hw : 0 ≤ w) (hu : 0 < u) (hv0 : 0 < v0) (hcap : w ≤ u * v0) :
    0 ≤ asymPosProb w u v0 ∧
    0 ≤ asymNegProb w u v0 ∧
    0 ≤ asymZeroProb w u v0 ∧
    asymPosProb w u v0 + asymNegProb w u v0 + asymZeroProb w u v0 = 1 := by
  have huv_pos : 0 < u * v0 := mul_pos hu hv0
  have hsum_pos : 0 < u + v0 := add_pos hu hv0
  have hsum_ne : u + v0 ≠ 0 := ne_of_gt hsum_pos
  have hpair_nonneg : 0 ≤ asymPairProb w u v0 := div_nonneg hw (le_of_lt huv_pos)
  have hpair_le1 : asymPairProb w u v0 ≤ 1 := (div_le_one huv_pos).mpr hcap
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hpair_nonneg (le_of_lt hv0)) (le_of_lt hsum_pos)
  · exact div_nonneg (mul_nonneg hpair_nonneg (le_of_lt hu)) (le_of_lt hsum_pos)
  · unfold asymZeroProb; linarith
  · unfold asymPosProb asymNegProb asymZeroProb
    field_simp [hsum_ne]
    ring

/-- **Exact Zero Mean (`𝔼[Z] = 0`)** for the oriented two-point step `+u / -v0`. -/
theorem asymmetric_step_zero_mean {w u v0 : ℝ} (hu : 0 < u) (hv0 : 0 < v0) :
    asymPosProb w u v0 * u + asymNegProb w u v0 * (-v0) + asymZeroProb w u v0 * 0 = 0 := by
  have hsum_ne : u + v0 ≠ 0 := ne_of_gt (add_pos hu hv0)
  unfold asymPosProb asymNegProb asymZeroProb
  field_simp [hsum_ne]
  ring

/-- **Exact Second-Moment Matching (`𝔼[Z²] = w`)** for the oriented two-point step `+u / -v0`. -/
theorem asymmetric_step_exact_variance {w u v0 : ℝ} (hu : 0 < u) (hv0 : 0 < v0) :
    asymPosProb w u v0 * u ^ 2 + asymNegProb w u v0 * (-v0) ^ 2 +
      asymZeroProb w u v0 * 0 ^ 2 = w := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hv0_ne : v0 ≠ 0 := ne_of_gt hv0
  have hsum_ne : u + v0 ≠ 0 := ne_of_gt (add_pos hu hv0)
  unfold asymPosProb asymNegProb asymZeroProb asymPairProb
  field_simp [hu_ne, hv0_ne, hsum_ne]
  ring

/-- **Oriented Drift vs. Chi-Square Cancellation (`MARGINALS.md` Section 6)**:
along the favorable `+u` direction (`-u · D + C1 · u² / m`), stepping up to `u ≤ κ · m · D`
with `C1 · κ ≤ 1` completely cancels the quadratic chi-square penalty, explaining why
`k ≤ 2` achieves `r1 = 0` with only `O(log n)` overhead. -/
theorem asymmetric_step_kl_cancel {u m D C1 κ : ℝ}
    (hu : 0 ≤ u) (hm : 0 < m) (hD : 0 < D) (hC1 : 0 ≤ C1)
    (hstep : u ≤ κ * m * D) (hκ : C1 * κ ≤ 1) :
    -u * D + C1 * u ^ 2 / m ≤ 0 := by
  have hmD_pos : 0 < m * D := mul_pos hm hD
  have hC1u_le : C1 * u ≤ m * D := by
    calc C1 * u ≤ C1 * (κ * m * D) := mul_le_mul_of_nonneg_left hstep hC1
      _ = (C1 * κ) * (m * D) := by ring
      _ ≤ 1 * (m * D) := mul_le_mul_of_nonneg_right hκ (le_of_lt hmD_pos)
      _ = m * D := one_mul _
  have hnum : C1 * u ^ 2 ≤ u * D * m := by
    have h1 : u * (C1 * u) ≤ u * (m * D) := mul_le_mul_of_nonneg_left hC1u_le hu
    linarith
  have hdiv : C1 * u ^ 2 / m ≤ u * D := (div_le_iff₀ hm).mpr hnum
  linarith

/-- **Expected Log-Likelihood Suppression Under the Oriented Asymmetric Step**:
combining exact cancellation on the `+u` branch with the small `-v0` counterbalance reduces the
expected KL cost to `(w / (u + v0)) · (D + C1 · v0 / m)`. -/
theorem asymmetric_step_expected_kl_bound {w u v0 m D C1 κ : ℝ}
    (hw : 0 ≤ w) (hu : 0 < u) (hv0 : 0 < v0) (hm : 0 < m) (hD : 0 < D) (hC1 : 0 ≤ C1)
    (hstep : u ≤ κ * m * D) (hκ : C1 * κ ≤ 1) :
    asymPosProb w u v0 * (-u * D + C1 * u ^ 2 / m) +
      asymNegProb w u v0 * (v0 * D + C1 * v0 ^ 2 / m) ≤
      (w / (u + v0)) * (D + C1 * v0 / m) := by
  have huv_pos : 0 < u * v0 := mul_pos hu hv0
  have hsum_pos : 0 < u + v0 := add_pos hu hv0
  have hpos_prob_nonneg : 0 ≤ asymPosProb w u v0 := by
    unfold asymPosProb asymPairProb
    exact div_nonneg (mul_nonneg (div_nonneg hw (le_of_lt huv_pos)) (le_of_lt hv0))
      (le_of_lt hsum_pos)
  have hcancel : -u * D + C1 * u ^ 2 / m ≤ 0 :=
    asymmetric_step_kl_cancel (le_of_lt hu) hm hD hC1 hstep hκ
  have hfirst_nonpos : asymPosProb w u v0 * (-u * D + C1 * u ^ 2 / m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos_prob_nonneg hcancel
  have hsecond_eq :
      asymNegProb w u v0 * (v0 * D + C1 * v0 ^ 2 / m) =
        (w / (u + v0)) * (D + C1 * v0 / m) := by
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hv0_ne : v0 ≠ 0 := ne_of_gt hv0
    have hsum_ne : u + v0 ≠ 0 := ne_of_gt hsum_pos
    have hm_ne : m ≠ 0 := ne_of_gt hm
    unfold asymNegProb asymPairProb
    field_simp [hu_ne, hv0_ne, hsum_ne, hm_ne]
  linarith

/-! ## Transitive Kernel Axiom Audit (1:1 Coverage of All Public Theorems) -/

#print axioms gaussMoment_odd
#print axioms gaussMoment_even
#print axioms gaussE_linear
#print axioms gaussE_stein
#print axioms he_deriv
#print axioms he_natDegree_and_leadingCoeff
#print axioms gaussE_mul_He_succ
#print axioms gaussE_orthog_lt_degree
#print axioms he_orthog_lower
#print axioms he_norm_sq
#print axioms gaussE_sq_pos
#print axioms he_closed_forms
#print axioms he_largest_root_j1
#print axioms he_largest_root_j2
#print axioms he_largest_root_j3
#print axioms he_largest_root_j4
#print axioms hermite_roots_strict_mono
#print axioms gauss_hermite_quad_j1_deg2
#print axioms gauss_hermite_quad_j1
#print axioms gauss_hermite_quad_j2_deg4
#print axioms gauss_hermite_quad_j2
#print axioms gauss_hermite_quad_j3_deg6
#print axioms gauss_hermite_quad_j3
#print axioms halfspace_pos_j1
#print axioms halfspace_pos_j2
#print axioms halfspace_pos_j3
#print axioms he_largest_root_quotients
#print axioms witness_gaussE_pos
#print axioms witness_nonpos_left
#print axioms moment_matching_poly_eq
#print axioms moment_matching_tail_lower
#print axioms hermite_converse_tail_bound
#print axioms counting_converse_bridge
#print axioms counting_converse_bridge_pow2
#print axioms asymmetric_step_valid_probs
#print axioms asymmetric_step_zero_mean
#print axioms asymmetric_step_exact_variance
#print axioms asymmetric_step_kl_cancel
#print axioms asymmetric_step_expected_kl_bound

end Stage19LV5.HermiteMarginal
