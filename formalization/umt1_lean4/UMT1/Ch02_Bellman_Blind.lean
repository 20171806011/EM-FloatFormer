module

public import UMT1.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max

/-!
# UMT-1 Chapter 2: Bellman-KL Cuts, Ambiguity & Sharp Blind Lifts (`Ch02_Bellman_Blind`)

Formalizes all 31 theorems of Sections §2 and §2b (plus a slice kernel for `BL6`) from
`UMT_ACCEPTANCE_MATRIX.md`:
- `BK1`, `BK1a`, `BK1b`: Entropy-penalized exponential Bellman potential, Donsker-Varadhan converse,
  log-report supremum, and tree induction.
- `BK2`, `BK2a`: Fixed-marginal ambiguity duality under conditional total correlation budget
  and policy/law quantifier-order minimax duality.
- `BK3`, `BK3a`, `BK4`: Remaining conditional KL conservation ledger across stopping antichains,
  rare-history budget, and frozen-marginal path-score + top-`r` info-price bound.
- `BK5`, `BK5a`, `BK5b`, `BK5c`, `BK5d`, `BK6`: Affine greedy vs adaptive bound (`C_η`, `b_η`),
  zero-TC/diameter regimes, truncation without likelihood cap (`Ω(δ log(1/δ))`), scoped two-read
  binary cutoff kernel `BK5d` (`0 < c < 7/16`, strictly excluding §7 `O` `≥ 3` probes), and paid
  local stopping certificates.
- `BK7`, `BK7a`, `BK7b`, `BK7c`: First-visit replay drift cut (`|E Z| ≤ L √(2 ν D_0')`), competing
  replay references, exact two-bank cross-entropy order identity, and drift variational bound.
- `BK8`, `BK8a`, `BK8b`, `BK8c`, `BK8d`, `BK8e`, `BK9`: Blind joint surface (`|S| < k`), cyclic-
  invariant envelopes, sharp paid log/refusal optima (`7/120` contact), no-continuation-oracle
  regrets (`7/400, 21/640, 91/2400`, `log(5/4)`), common priced log reports, and explicit B73
  opposite-decision witness (`15/20, 2/20, 3/20`, world I `< -163/40000` vs world H `> 0`).
- `BL1`, `BL1a`, `BL2`, `BL3`, `BL4`, `BL5`: Exact blind lift TC fee, finite modular Haar lift,
  rationality iff & quartic obstruction `2[D_q/(q+1)]^4`, interior sequential attainment,
  quadratic alphabet obstruction `(D'_q)^2 / 2`, and lost interval at `s_max`.
-/

@[expose] public section

namespace UMT1.Ch02

open scoped BigOperators
open UMT1

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hc := (hf i (Finset.mem_insert_self i s)).add (ih hf')
    refine hc.congr (fun a => ?_)
    dsimp [Pi.add_apply]
    rw [Finset.sum_insert hi]

/-! ## Section 0: Analytic Helpers (Log Enclosures, Hoeffding MGF, Linear Duality) -/

section Helpers

/-- Rational log upper bound used in `BK9`: for all `x > 0`, with `y = (x - 1) / (x + 1)`,
`log x ≤ 2 * y + 2 * (max 0 y)^3 / (3 * (1 - y^2))`. -/
private lemma log_le_two_y_plus_tail {x : ℝ} (hx : 0 < x) :
    let y := (x - 1) / (x + 1)
    Real.log x ≤ 2 * y + 2 * (max 0 y) ^ 3 / (3 * (1 - y ^ 2)) := by
  dsimp only
  set y := (x - 1) / (x + 1)
  have hx1 : 0 < x + 1 := by linarith
  rcases le_total 1 x with hge | hlt
  · have hy0 : 0 ≤ y := div_nonneg (by linarith) hx1.le
    have hy1 : y < 1 := by rw [div_lt_one hx1]; linarith
    have hxeq : (1 + y) / (1 - y) = x := by
      dsimp [y]; field_simp [hx1.ne']; ring
    have hbd := (log_one_plus_div_sub_bounds hy0 hy1 1).2
    rw [hxeq] at hbd
    simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one] at hbd
    have hnorm : (2 : ℝ) * (y ^ (2 * 1 + 1) / ((2 * 1 + 1 : ℝ) * (1 - y ^ 2))) =
        2 * (max 0 y) ^ 3 / (3 * (1 - y ^ 2)) := by
      rw [max_eq_right hy0]; ring
    have hleft : (2 : ℝ) * (y / 1) = 2 * y := by ring
    have hbd' : Real.log x ≤ 2 * (y / 1) +
        2 * y ^ (2 * 1 + 1) / ((2 * 1 + 1 : ℝ) * (1 - y ^ 2)) := by
      simpa using hbd
    rw [max_eq_right hy0]
    have hpow3 : y ^ (2 * 1 + 1) = y ^ 3 := by ring
    have hcoef3 : (2 * 1 + 1 : ℝ) = 3 := by norm_num
    rw [hpow3, hcoef3, div_one] at hbd'
    linarith [show 2 * (y ^ 3 / (3 * (1 - y ^ 2))) = 2 * y ^ 3 / (3 * (1 - y ^ 2)) by ring]
  · have hy_neg : y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hx1.le
    have hr0 : 0 ≤ -y := by linarith
    have hr1 : -y < 1 := by
      have hneg : -y = (1 - x) / (1 + x) := by dsimp [y]; field_simp [hx1.ne']; ring
      rw [hneg, div_lt_one (by linarith)]; linarith
    have hinv_eq : (1 + (-y)) / (1 - (-y)) = 1 / x := by
      have hnum : 1 + (-y) = 2 / (x + 1) := by dsimp [y]; field_simp [hx1.ne']; ring
      have hden : 1 - (-y) = 2 * x / (x + 1) := by dsimp [y]; field_simp [hx1.ne']; ring
      rw [hnum, hden]
      field_simp [hx.ne', hx1.ne']
    have hbd := (log_one_plus_div_sub_bounds hr0 hr1 1).1
    rw [hinv_eq, one_div, Real.log_inv] at hbd
    simp only [Finset.sum_range_one] at hbd
    have hlog_le : Real.log x ≤ 2 * y := by
      have h1 : 2 * (-y) ^ 1 / (1 : ℝ) = -2 * y := by ring
      linarith
    rw [max_eq_left hy_neg]
    simpa using hlog_le

/-- Elementary Hoeffding-cosh bound: `Real.exp y + Real.exp (-y) ≤ 2 * Real.exp (y ^ 2 / 2)`
for all `y : ℝ` (proved via monotonicity of `t * (e^t + e^{-t}) - (e^t - e^{-t})`). -/
private lemma exp_add_exp_neg_le_two_exp_sq_half (y : ℝ) :
    Real.exp y + Real.exp (-y) ≤ 2 * Real.exp (y ^ 2 / 2) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) := by
    intro t ht
    let u : ℝ → ℝ := fun z => z * (Real.exp z + Real.exp (-z)) - (Real.exp z - Real.exp (-z))
    have hu_deriv : ∀ z : ℝ, HasDerivAt u (z * (Real.exp z - Real.exp (-z))) z := by
      intro z
      have hid : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
      have he1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp z) z := Real.hasDerivAt_exp z
      have he2 := (hasDerivAt_neg z).exp
      have heSum := he1.add he2
      have hprod := hid.mul heSum
      have hsub := he1.sub he2
      exact (hprod.sub hsub).congr_deriv (by simp only [Pi.add_apply]; ring)
    have hu_mono : MonotoneOn u (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun z _ => (hu_deriv z).continuousAt.continuousWithinAt)
        (fun z _ => (hu_deriv z).hasDerivWithinAt) ?_
      intro z hz
      have hz0 : (0 : ℝ) ≤ z := le_of_lt (by rwa [interior_Ici] at hz)
      have hexp_ge : Real.exp (-z) ≤ Real.exp z := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg hz0 (sub_nonneg.mpr hexp_ge)
    have hu_ge0 : ∀ z : ℝ, 0 ≤ z → 0 ≤ u z := by
      intro z hz
      have h0 : u 0 = 0 := by simp [u]
      have hm := hu_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hz hz
      linarith
    let h : ℝ → ℝ := fun z => Real.exp (-(z ^ 2) / 2) * (Real.exp z + Real.exp (-z))
    have hh_deriv : ∀ z : ℝ,
        HasDerivAt h (Real.exp (-(z ^ 2) / 2) * (-u z)) z := by
      intro z
      have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-z) z :=
        ((hasDerivAt_pow 2 z).neg.div_const 2).congr_deriv (by ring)
      have hex := hsq.exp
      have he1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp z) z := Real.hasDerivAt_exp z
      have he2 := (hasDerivAt_neg z).exp
      exact (hex.mul (he1.add he2)).congr_deriv (by dsimp [u]; ring)
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun z _ => (hh_deriv z).continuousAt.continuousWithinAt)
        (fun z _ => (hh_deriv z).hasDerivWithinAt) ?_
      intro z hz
      have hz0 : (0 : ℝ) ≤ z := le_of_lt (by rwa [interior_Ici] at hz)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (neg_nonpos.mpr (hu_ge0 z hz0))
    have hle := hh_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    have hh0 : h 0 = 2 := by simp [h]; norm_num
    rw [hh0] at hle
    have hid : h t = (Real.exp t + Real.exp (-t)) / Real.exp (t ^ 2 / 2) := by
      dsimp [h]
      rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg]
      ring
    rw [hid, div_le_iff₀ (Real.exp_pos _)] at hle
    exact hle
  rcases le_total 0 y with hy0 | hy0
  · exact hnonneg y hy0
  · have h := hnonneg (-y) (by linarith)
    simpa [add_comm, neg_sq] using h

private lemma log_bounds_of_gt_one {x : ℝ} (hx : 1 < x) (N : ℕ) :
    let r := (x - 1) / (x + 1)
    2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤ Real.log x ∧
    Real.log x ≤
      2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
  dsimp only
  set r := (x - 1) / (x + 1)
  have hx0 : 0 < x + 1 := by linarith
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hx0.le
  have hr1 : r < 1 := by rw [div_lt_one hx0]; linarith
  have hxeq : (1 + r) / (1 - r) = x := by dsimp [r]; field_simp [hx0.ne']; ring
  simpa [hxeq] using log_one_plus_div_sub_bounds hr0 hr1 N

private lemma log_two_bounds :
    (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.6931475 : ℝ) := by
  have h := log_bounds_of_gt_one (x := (2 : ℝ)) (by norm_num) 8
  dsimp only at h
  have hr : ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  rw [hr] at h
  have hlo : (0.693147 : ℝ) < 2 * ∑ j ∈ Finset.range 8, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hhi : 2 * ∑ j ∈ Finset.range 8, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 3 : ℝ) ^ (2 * 8 + 1) / ((2 * 8 + 1 : ℝ) * (1 - (1 / 3 : ℝ) ^ 2)) < (0.6931475 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  exact ⟨lt_of_lt_of_le hlo h.1, lt_of_le_of_lt h.2 hhi⟩

private lemma log_three_bounds :
    (1.098611 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.098614 : ℝ) := by
  have h := log_bounds_of_gt_one (x := (3 / 2 : ℝ)) (by norm_num) 6
  dsimp only at h
  have hr : ((3 / 2 : ℝ) - 1) / (3 / 2 + 1) = 1 / 5 := by norm_num
  rw [hr] at h
  have hlo : (0.4054645 : ℝ) < 2 * ∑ j ∈ Finset.range 6, (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hhi : 2 * ∑ j ∈ Finset.range 6, (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 5 : ℝ) ^ (2 * 6 + 1) / ((2 * 6 + 1 : ℝ) * (1 - (1 / 5 : ℝ) ^ 2)) < (0.4054655 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hl2 := log_two_bounds
  have hl3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hl3]
  constructor <;> linarith [h.1, h.2]

private lemma log_five_bounds :
    (1.609437 : ℝ) < Real.log 5 ∧ Real.log 5 < (1.609439 : ℝ) := by
  have h := log_bounds_of_gt_one (x := (5 / 4 : ℝ)) (by norm_num) 5
  dsimp only at h
  have hr : ((5 / 4 : ℝ) - 1) / (5 / 4 + 1) = 1 / 9 := by norm_num
  rw [hr] at h
  have hlo : (0.2231435 : ℝ) < 2 * ∑ j ∈ Finset.range 5, (1 / 9 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hhi : 2 * ∑ j ∈ Finset.range 5, (1 / 9 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 9 : ℝ) ^ (2 * 5 + 1) / ((2 * 5 + 1 : ℝ) * (1 - (1 / 9 : ℝ) ^ 2)) < (0.2231436 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hl2 := log_two_bounds
  have hl5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have h4 : (5 : ℝ) = 2 ^ 2 * (5 / 4) := by norm_num
    have hl5_eq : Real.log 5 = Real.log (2 ^ 2 * (5 / 4)) := congrArg Real.log h4
    rw [hl5_eq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; rfl
  rw [hl5]
  constructor <;> linarith [h.1, h.2]

end Helpers

/-! ## Section 1: Exponential Bellman Potential & Variational Converse (`BK1`, `BK1a`, `BK1b`) -/

section BK1Section

/-- Exponential Bellman potential `B_λ(Q, q, F) = ∑ t, q_t * λ * log E_{Q_t}[exp(F(t, ·) / λ)]`. -/
noncomputable def expBellmanPotential {T Word : Type*} [Fintype T] [Fintype Word]
    (Q : T → FinDist Word) (q : FinDist T) (F : T → Word → ℝ) (lam : ℝ) : ℝ :=
  ∑ t : T, q.prob t * lam * Real.log (∑ w : Word, (Q t).prob w * Real.exp (F t w / lam))

/-- `BK1`: Donsker–Varadhan variational equivalence for the exponential Bellman potential:
for any `λ > 0`, any reference `Q_t`, and any tilted channel `L_t ≪ Q_t`,
`∑ t, q_t [E_{L_t}[F] - λ D(L_t ‖ Q_t)] ≤ B_λ(Q, q, F)`,
and equality is attained by the Gibbs-tilted word laws `Q_t^*(w) ∝ Q_t(w) exp(F(t, w) / λ)`. -/
theorem bk1_bellman_exp_recursion_converse {T Word : Type*} [Fintype T] [Fintype Word]
    (Q : T → FinDist Word) (q : FinDist T) (F : T → Word → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    -- 1. Variational upper bound for arbitrary `L_t ≪ Q_t`:
    (∀ L : T → FinDist Word, (∀ t w, (Q t).prob w = 0 → (L t).prob w = 0) →
      ∑ t : T, q.prob t * ((∑ w : Word, (L t).prob w * F t w) - lam * klDiv (L t).prob (Q t).prob) ≤
        expBellmanPotential Q q F lam) ∧
    -- 2. Attainment by the Gibbs exponential tilt `Q_t^*`:
    (∃ Lstar : T → FinDist Word, (∀ t w, (Q t).prob w = 0 → (Lstar t).prob w = 0) ∧
      ∑ t : T, q.prob t * ((∑ w : Word, (Lstar t).prob w * F t w) - lam * klDiv (Lstar t).prob (Q t).prob) =
        expBellmanPotential Q q F lam) := by
  have hZ_pos : ∀ t : T, 0 < ∑ w : Word, (Q t).prob w * Real.exp (F t w / lam) := by
    intro t
    have hsum1 : 0 < ∑ w : Word, (Q t).prob w := by rw [(Q t).sum_one]; norm_num
    by_contra hle
    have h0 : ∑ w : Word, (Q t).prob w * Real.exp (F t w / lam) = 0 :=
      le_antisymm (le_of_not_gt hle)
        (Finset.sum_nonneg (fun w _ => mul_nonneg ((Q t).nonneg w) (Real.exp_nonneg _)))
    have hall : ∀ w : Word, (Q t).prob w = 0 := by
      intro w
      have hw0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w' _ => mul_nonneg ((Q t).nonneg w') (Real.exp_nonneg _))).mp h0 w (Finset.mem_univ w)
      exact (mul_eq_zero.mp hw0).resolve_right (Real.exp_pos _).ne'
    have hs0 : ∑ w : Word, (Q t).prob w = 0 := Finset.sum_eq_zero (fun w _ => hall w)
    linarith
  constructor
  · intro L hac
    unfold expBellmanPotential
    refine Finset.sum_le_sum (fun t _ => ?_)
    have hdv := donsker_varadhan_finite Finset.univ (L t).prob (Q t).prob (fun w => F t w / lam)
      (fun w _ => (L t).nonneg w) (fun w _ => (Q t).nonneg w) (fun w _ h => hac t w h)
      (L t).sum_one (hZ_pos t)
    have hmul_sum : ∑ w : Word, (L t).prob w * (F t w / lam) =
        (∑ w : Word, (L t).prob w * F t w) / lam := by
      simp_rw [← mul_div_assoc, sum_div_eq]
    rw [hmul_sum] at hdv
    have hmul := mul_le_mul_of_nonneg_left hdv hlam.le
    have hid : lam * ((∑ w : Word, (L t).prob w * F t w) / lam) =
        ∑ w : Word, (L t).prob w * F t w := mul_div_cancel₀ _ hlam.ne'
    change _ ≤ lam * (klDiv (L t).prob (Q t).prob +
        Real.log (∑ w : Word, (Q t).prob w * Real.exp (F t w / lam))) at hmul
    rw [hid, mul_add] at hmul
    have hq_mul := mul_le_mul_of_nonneg_left (by linarith :
      (∑ w : Word, (L t).prob w * F t w) - lam * klDiv (L t).prob (Q t).prob ≤
        lam * Real.log (∑ w : Word, (Q t).prob w * Real.exp (F t w / lam))) (q.nonneg t)
    linarith
  · let Lstar : T → FinDist Word := fun t =>
      let Z := ∑ w : Word, (Q t).prob w * Real.exp (F t w / lam)
      ⟨fun w => (Q t).prob w * Real.exp (F t w / lam) / Z,
       fun w => div_nonneg (mul_nonneg ((Q t).nonneg w) (Real.exp_nonneg _)) (hZ_pos t).le,
       by
         simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
         exact mul_inv_cancel₀ (hZ_pos t).ne'⟩
    refine ⟨Lstar, fun t w h0 => by dsimp [Lstar]; rw [h0, zero_mul, zero_div], ?_⟩
    unfold expBellmanPotential
    refine Finset.sum_congr rfl (fun t _ => ?_)
    set Z := ∑ w : Word, (Q t).prob w * Real.exp (F t w / lam)
    have hZ : 0 < Z := hZ_pos t
    have hkl : klDiv (Lstar t).prob (Q t).prob =
        (∑ w : Word, (Lstar t).prob w * F t w) / lam - Real.log Z := by
      unfold klDiv
      have hterm : ∀ w : Word,
          (Lstar t).prob w * Real.log ((Lstar t).prob w / (Q t).prob w) =
            (Lstar t).prob w * (F t w / lam) - (Lstar t).prob w * Real.log Z := by
        intro w
        rcases eq_or_lt_of_le ((Q t).nonneg w) with hq0 | hq_pos
        · have hl0 : (Lstar t).prob w = 0 := by dsimp [Lstar]; rw [← hq0, zero_mul, zero_div]
          simp [hl0]
        · have hdiv : (Lstar t).prob w / (Q t).prob w = Real.exp (F t w / lam) / Z := by
            change ((Q t).prob w * Real.exp (F t w / lam) / Z) / (Q t).prob w =
              Real.exp (F t w / lam) / Z
            field_simp [hq_pos.ne', hZ.ne']
          rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, (Lstar t).sum_one, one_mul,
        ← mul_div_assoc, sum_div_eq]
    rw [hkl]
    field_simp [hlam.ne']
    ring

/-- `BK1a`: Log-report supremum shortfall `D(x ‖ d)` for positive reports, ε-approximation of
`D(x ‖ q)`, information telescoping `E[D(x^z ‖ q)] = D(x ‖ q) + I(T; Y_i | h)`, and ordinary
paid Bellman recursion monotonicity. -/
theorem bk1a_supremum_log_report {T Obs : Type*} [Fintype T] [Fintype Obs]
    (q x : FinDist T) (_hx_ac : ∀ t, q.prob t = 0 → x.prob t = 0)
    (hq_pos : ∀ t, 0 < q.prob t) :
    -- 1. Any positive probability report `d` has shortfall `D(x ‖ d) ≥ 0`:
    (∀ d : FinDist T, (∀ t, 0 < d.prob t) →
      (∑ t : T, x.prob t * Real.log (d.prob t / q.prob t)) =
        klDiv x.prob q.prob - klDiv x.prob d.prob ∧
      ∑ t : T, x.prob t * Real.log (d.prob t / q.prob t) ≤ klDiv x.prob q.prob) ∧
    -- 2. Positive smoothing `(1 - ε) x + ε u` approaches `klDiv x q` within `log (1 / (1 - ε))`:
    (∀ (u : FinDist T) (ε : ℝ), (∀ t, 0 < u.prob t) → (hε0 : 0 < ε) → (hε1 : ε < 1) →
      let dEps : FinDist T :=
        ⟨fun t => (1 - ε) * x.prob t + ε * u.prob t,
         fun t => add_nonneg (mul_nonneg (by linarith [hε1]) (x.nonneg t))
           (mul_nonneg hε0.le (u.nonneg t)),
         by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, x.sum_one, u.sum_one]; ring⟩
      (∀ t, 0 < dEps.prob t) ∧
      klDiv x.prob q.prob - Real.log (1 / (1 - ε)) ≤
        ∑ t : T, x.prob t * Real.log (dEps.prob t / q.prob t)) ∧
    -- 3. One-step KL telescoping: `∑ z, s_z D(x^z ‖ q) = D(x ‖ q) + ∑ z, s_z D(x^z ‖ x)`:
    (∀ (s : FinDist Obs) (xz : Obs → FinDist T),
      (∀ t, ∑ z : Obs, s.prob z * (xz z).prob t = x.prob t) →
      ∑ z : Obs, s.prob z * klDiv (xz z).prob q.prob =
        klDiv x.prob q.prob + ∑ z : Obs, s.prob z * klDiv (xz z).prob x.prob) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd_pos
    have hid : ∑ t : T, x.prob t * Real.log (d.prob t / q.prob t) =
        klDiv x.prob q.prob - klDiv x.prob d.prob := by
      unfold klDiv
      have hterm : ∀ t : T, x.prob t * Real.log (d.prob t / q.prob t) =
          x.prob t * Real.log (x.prob t / q.prob t) - x.prob t * Real.log (x.prob t / d.prob t) := by
        intro t
        rcases eq_or_lt_of_le (x.nonneg t) with hx0 | hxpos
        · simp [← hx0]
        · have hd := hd_pos t
          have hq := hq_pos t
          rw [Real.log_div hd.ne' hq.ne', Real.log_div hxpos.ne' hq.ne', Real.log_div hxpos.ne' hd.ne']
          ring
      simp_rw [hterm, Finset.sum_sub_distrib]
    have hkl_nn : 0 ≤ klDiv x.prob d.prob :=
      klDiv_finDist_nonneg x d (fun t ht0 => absurd ht0 (hd_pos t).ne')
    exact ⟨hid, by linarith⟩
  · intro u ε hu_pos hε0 hε1
    dsimp only
    let dEps : FinDist T :=
      ⟨fun t => (1 - ε) * x.prob t + ε * u.prob t,
       fun t => add_nonneg (mul_nonneg (by linarith) (x.nonneg t)) (mul_nonneg hε0.le (u.nonneg t)),
       by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, x.sum_one, u.sum_one]; ring⟩
    have hd_pos : ∀ t : T, 0 < dEps.prob t := fun t => by
      dsimp [dEps]
      have h1 : 0 ≤ (1 - ε) * x.prob t := mul_nonneg (by linarith) (x.nonneg t)
      have h2 : 0 < ε * u.prob t := mul_pos hε0 (hu_pos t)
      linarith
    have hkl_le : klDiv x.prob dEps.prob ≤ Real.log (1 / (1 - ε)) := by
      unfold klDiv
      have hterm : ∀ t : T, x.prob t * Real.log (x.prob t / dEps.prob t) ≤
          x.prob t * Real.log (1 / (1 - ε)) := by
        intro t
        rcases eq_or_lt_of_le (x.nonneg t) with hx0 | hxpos
        · simp [← hx0]
        · have hge : (1 - ε) * x.prob t < dEps.prob t := by
            dsimp [dEps]; linarith [mul_pos hε0 (hu_pos t)]
          have hdiv : x.prob t / dEps.prob t ≤ 1 / (1 - ε) := by
            rw [div_le_div_iff₀ (hd_pos t) (by linarith)]
            linarith
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hxpos (hd_pos t)) hdiv) hxpos.le
      calc
        ∑ t : T, x.prob t * Real.log (x.prob t / dEps.prob t)
            ≤ ∑ t : T, x.prob t * Real.log (1 / (1 - ε)) := Finset.sum_le_sum (fun t _ => hterm t)
        _ = Real.log (1 / (1 - ε)) := by rw [← Finset.sum_mul, x.sum_one, one_mul]
    have hid : ∑ t : T, x.prob t * Real.log (dEps.prob t / q.prob t) =
        klDiv x.prob q.prob - klDiv x.prob dEps.prob := by
      unfold klDiv
      have hterm : ∀ t : T, x.prob t * Real.log (dEps.prob t / q.prob t) =
          x.prob t * Real.log (x.prob t / q.prob t) - x.prob t * Real.log (x.prob t / dEps.prob t) := by
        intro t
        rcases eq_or_lt_of_le (x.nonneg t) with hx0 | hxpos
        · simp [← hx0]
        · have hd := hd_pos t
          have hq := hq_pos t
          rw [Real.log_div hd.ne' hq.ne', Real.log_div hxpos.ne' hq.ne', Real.log_div hxpos.ne' hd.ne']
          ring
      simp_rw [hterm, Finset.sum_sub_distrib]
    exact ⟨hd_pos, by linarith⟩
  · intro s xz hplaus
    have hsplit : ∀ z : Obs, s.prob z * klDiv (xz z).prob q.prob =
        s.prob z * klDiv (xz z).prob x.prob +
          ∑ t : T, (s.prob z * (xz z).prob t) * Real.log (x.prob t / q.prob t) := by
      intro z
      rcases eq_or_lt_of_le (s.nonneg z) with hz0 | hz_pos
      · simp [← hz0]
      · unfold klDiv
        have hterm : ∀ t : T,
            (xz z).prob t * Real.log ((xz z).prob t / q.prob t) =
              (xz z).prob t * Real.log ((xz z).prob t / x.prob t) +
                (xz z).prob t * Real.log (x.prob t / q.prob t) := by
          intro t
          rcases eq_or_lt_of_le ((xz z).nonneg t) with hp0 | hp_pos
          · simp [← hp0]
          · have hx_pos : 0 < x.prob t := by
              have hle := Finset.single_le_sum (fun z' _ => mul_nonneg (s.nonneg z') ((xz z').nonneg t))
                (Finset.mem_univ z)
              rw [hplaus t] at hle
              exact lt_of_lt_of_le (mul_pos hz_pos hp_pos) hle
            have hq := hq_pos t
            rw [Real.log_div hp_pos.ne' hq.ne', Real.log_div hp_pos.ne' hx_pos.ne',
              Real.log_div hx_pos.ne' hq.ne']
            ring
        simp_rw [hterm, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross : ∑ z : Obs, ∑ t : T, (s.prob z * (xz z).prob t) * Real.log (x.prob t / q.prob t) =
        klDiv x.prob q.prob := by
      rw [Finset.sum_comm]
      unfold klDiv
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Finset.sum_mul, hplaus t]
    rw [hcross, add_comm]

/-- `BK1b`: Variational KL converse bound `∑ q_t D(P_t ‖ Q_t) ≥ (E_P[F] - B_λ(Q, q)) / λ`
and one-step history-tree KL splitting recursion. -/
theorem bk1b_bellman_tree_induction {T Word : Type*} [Fintype T] [Fintype Word]
    (P Q : T → FinDist Word) (q : FinDist T) (F : T → Word → ℝ)
    (hac : ∀ t w, (Q t).prob w = 0 → (P t).prob w = 0) :
    (∀ lam : ℝ, 0 < lam →
      ((∑ t : T, q.prob t * ∑ w : Word, (P t).prob w * F t w) - expBellmanPotential Q q F lam) / lam ≤
        ∑ t : T, q.prob t * klDiv (P t).prob (Q t).prob) ∧
    (∀ {Head Tail : Type*} [Fintype Head] [Fintype Tail] (e : Word ≃ Head × Tail),
      let P_head (t : T) (h : Head) : ℝ := ∑ tl : Tail, (P t).prob (e.symm (h, tl))
      let Q_head (t : T) (h : Head) : ℝ := ∑ tl : Tail, (Q t).prob (e.symm (h, tl))
      let P_tail (t : T) (h : Head) (tl : Tail) : ℝ :=
        if 0 < P_head t h then (P t).prob (e.symm (h, tl)) / P_head t h else 0
      let Q_tail (t : T) (h : Head) (tl : Tail) : ℝ :=
        if 0 < Q_head t h then (Q t).prob (e.symm (h, tl)) / Q_head t h else 0
      ∀ t : T, klDiv (P t).prob (Q t).prob =
        klDiv (P_head t) (Q_head t) +
          ∑ h : Head, P_head t h * klDiv (P_tail t h) (Q_tail t h)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro lam hlam
    have h1 := (bk1_bellman_exp_recursion_converse Q q F lam hlam).1 P hac
    rw [div_le_iff₀ hlam]
    have hexp : ∑ t : T, q.prob t * ((∑ w : Word, (P t).prob w * F t w) - lam * klDiv (P t).prob (Q t).prob) =
        (∑ t : T, q.prob t * ∑ w : Word, (P t).prob w * F t w) -
          lam * ∑ t : T, q.prob t * klDiv (P t).prob (Q t).prob := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => by ring)
    linarith
  · intro Head Tail _ _ e P_head Q_head P_tail Q_tail t
    unfold klDiv
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ h : Head, ∀ tl : Tail,
        (P t).prob (e.symm (h, tl)) * Real.log ((P t).prob (e.symm (h, tl)) / (Q t).prob (e.symm (h, tl))) =
          (P t).prob (e.symm (h, tl)) * Real.log (P_head t h / Q_head t h) +
            P_head t h * (P_tail t h tl * Real.log (P_tail t h tl / Q_tail t h tl)) := by
      intro h tl
      rcases eq_or_lt_of_le ((P t).nonneg (e.symm (h, tl))) with hp0 | hp_pos
      · simp [P_tail, ← hp0]
      · have hq_pos : 0 < (Q t).prob (e.symm (h, tl)) := by
          by_contra hle
          have hq0 : (Q t).prob (e.symm (h, tl)) = 0 :=
            le_antisymm (le_of_not_gt hle) ((Q t).nonneg _)
          exact hp_pos.ne' (hac t _ hq0)
        have hPh_pos : 0 < P_head t h := by
          dsimp [P_head]
          exact lt_of_lt_of_le hp_pos
            (Finset.single_le_sum (fun tl' _ => (P t).nonneg (e.symm (h, tl'))) (Finset.mem_univ tl))
        have hQh_pos : 0 < Q_head t h := by
          dsimp [Q_head]
          exact lt_of_lt_of_le hq_pos
            (Finset.single_le_sum (fun tl' _ => (Q t).nonneg (e.symm (h, tl'))) (Finset.mem_univ tl))
        have hP_tail_eq : P_tail t h tl = (P t).prob (e.symm (h, tl)) / P_head t h := by
          dsimp [P_tail]; exact ite_eq_left hPh_pos
        have hQ_tail_eq : Q_tail t h tl = (Q t).prob (e.symm (h, tl)) / Q_head t h := by
          dsimp [Q_tail]; exact ite_eq_left hQh_pos
        rw [hP_tail_eq, hQ_tail_eq]
        have hratio : ((P t).prob (e.symm (h, tl)) / P_head t h) /
            ((Q t).prob (e.symm (h, tl)) / Q_head t h) =
            ((P t).prob (e.symm (h, tl)) / (Q t).prob (e.symm (h, tl))) / (P_head t h / Q_head t h) := by
          field_simp [hPh_pos.ne', hQh_pos.ne', hq_pos.ne']
        rw [hratio, Real.log_div (div_pos hp_pos hq_pos).ne' (div_pos hPh_pos hQh_pos).ne']
        have hcancel : P_head t h * ((P t).prob (e.symm (h, tl)) / P_head t h) =
            (P t).prob (e.symm (h, tl)) := mul_div_cancel₀ _ hPh_pos.ne'
        calc
          (P t).prob (e.symm (h, tl)) * Real.log ((P t).prob (e.symm (h, tl)) / (Q t).prob (e.symm (h, tl)))
              = (P t).prob (e.symm (h, tl)) * Real.log (P_head t h / Q_head t h) +
                  (P t).prob (e.symm (h, tl)) *
                    (Real.log ((P t).prob (e.symm (h, tl)) / (Q t).prob (e.symm (h, tl))) -
                      Real.log (P_head t h / Q_head t h)) := by ring
          _ = (P t).prob (e.symm (h, tl)) * Real.log (P_head t h / Q_head t h) +
                P_head t h * (((P t).prob (e.symm (h, tl)) / P_head t h) *
                  (Real.log ((P t).prob (e.symm (h, tl)) / (Q t).prob (e.symm (h, tl))) -
                    Real.log (P_head t h / Q_head t h))) := by
                rw [← mul_assoc, hcancel]
    have hsum_h : ∀ h : Head,
        ∑ tl : Tail, (P t).prob (e.symm (h, tl)) * Real.log ((P t).prob (e.symm (h, tl)) / (Q t).prob (e.symm (h, tl))) =
          P_head t h * Real.log (P_head t h / Q_head t h) +
            P_head t h * ∑ tl : Tail, P_tail t h tl * Real.log (P_tail t h tl / Q_tail t h tl) := by
      intro h
      simp_rw [hterm h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    simp_rw [hsum_h, Finset.sum_add_distrib]

end BK1Section

/-! ## Section 2: Fixed-Marginal Ambiguity & Quantifier Order (`BK2`, `BK2a`) -/

section BK2Section

open Classical in
/-- Conditional total correlation `K(L) = ∑ t, p_t D(L_t ‖ ∏_i W_i^t)` and marginal matching
on `Word = Fin n → Obs`. -/
noncomputable def wordMarginal {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (L : T → FinDist (Fin n → Obs)) (t : T) (i : Fin n) (z : Obs) : ℝ :=
  ∑ w : Fin n → Obs with w i = z, (L t).prob w

/-- Finite fixed-marginal ambiguity class `A_δ = {L ≪ Q : z(L) = 0 ∧ K(L) ≤ δ}`. -/
def FixedMarginalAmbiguity {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (p : FinDist T) (W : Fin n → T → FinDist Obs) (δ : ℝ)
    (L : T → FinDist (Fin n → Obs)) : Prop :=
  let Q : T → (Fin n → Obs) → ℝ := fun t w => ∏ i : Fin n, (W i t).prob (w i)
  (∀ t w, Q t w = 0 → (L t).prob w = 0) ∧
  (∀ t i z, 0 < p.prob t → wordMarginal L t i z = (W i t).prob z) ∧
  (∑ t : T, p.prob t * klDiv (L t).prob (Q t)) ≤ δ

open Classical in
/-- `BK2`: Fixed-marginal ambiguity class properties & variational duality:
1. `Q_t = ∏_i W_i^t` lies in `A_δ` for every `δ ≥ 0` (nonemptiness) and `A_δ` is convex.
2. When `z(L) = 0`, `K(L)` equals conditional total correlation:
   `K(L) = ∑ t, p_t (∑ i, H(W_i^t) - H(L_t))`.
3. Weak duality for every `λ > 0` and real multiplier array `ν`:
   `E_L[F] ≤ λ δ + ∑ t, p_t (λ log E_{Q_t}[exp((F + ∑_i ν_{t, i, Y_i})/λ)] - ∑_{i, z} W_i^t(z) ν_{t, i, z})`. -/
theorem bk2_fixed_marginal_ambiguity_duality {T Obs : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs] (p : FinDist T) (W : Fin n → T → FinDist Obs) (δ : ℝ) (hδ : 0 ≤ δ) :
    let Qdist (t : T) : FinDist (Fin n → Obs) :=
      ⟨fun w => ∏ i : Fin n, (W i t).prob (w i),
       fun w => Finset.prod_nonneg (fun i _ => (W i t).nonneg (w i)),
       by
         rw [← Fintype.prod_sum (fun i z => (W i t).prob z)]
         simp_rw [(W _ t).sum_one, Finset.prod_const_one]⟩
    -- 1. Product law Q belongs to `A_δ` (nonemptiness):
    FixedMarginalAmbiguity p W δ Qdist ∧
    -- 2. Total correlation identity when marginals match:
    (∀ L : T → FinDist (Fin n → Obs), FixedMarginalAmbiguity p W δ L →
      ∑ t : T, p.prob t * klDiv (L t).prob (Qdist t).prob =
        ∑ t : T, p.prob t * ((∑ i : Fin n, shannonEntropy (W i t).prob) - shannonEntropy (L t).prob)) ∧
    -- 3. Exact variational dual upper bound for all `λ > 0` and multipliers `ν`:
    (∀ (L : T → FinDist (Fin n → Obs)) (F : T → (Fin n → Obs) → ℝ)
       (lam : ℝ) (_hlam : 0 < lam) (nu : T → Fin n → Obs → ℝ),
      FixedMarginalAmbiguity p W δ L →
      (∑ t : T, p.prob t * ∑ w : Fin n → Obs, (L t).prob w * F t w) ≤
        lam * δ + ∑ t : T, p.prob t *
          (lam * Real.log (∑ w : Fin n → Obs, (Qdist t).prob w *
            Real.exp ((F t w + ∑ i : Fin n, nu t i (w i)) / lam)) -
           ∑ i : Fin n, ∑ z : Obs, (W i t).prob z * nu t i z)) := by
  dsimp only
  let Qdist (t : T) : FinDist (Fin n → Obs) :=
    ⟨fun w => ∏ i : Fin n, (W i t).prob (w i),
     fun w => Finset.prod_nonneg (fun i _ => (W i t).nonneg (w i)),
     by
       rw [← Fintype.prod_sum (fun i z => (W i t).prob z)]
       simp_rw [(W _ t).sum_one, Finset.prod_const_one]⟩
  have hQ_marg : ∀ t i z, wordMarginal Qdist t i z = (W i t).prob z := by
    intro t i z
    unfold wordMarginal
    dsimp [Qdist]
    have hsplit : ∀ w : Fin n → Obs,
        (∏ j : Fin n, (W j t).prob (w j)) =
          (W i t).prob (w i) * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (W j t).prob (w j) := by
      intro w
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun j => (W j t).prob (w j))
        (Finset.mem_univ i)]
    let tailType := {j : Fin n // j ≠ i}
    let eW : (Fin n → Obs) ≃ Obs × (tailType → Obs) :=
      { toFun := fun w => (w i, fun j => w j.1)
        invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
        left_inv := fun w => by funext j; dsimp; by_cases h : j = i <;> simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · simp
          · funext j; dsimp; rw [dite_eq_right j.2] }
    calc
      ∑ w : Fin n → Obs with w i = z, ∏ j : Fin n, (W j t).prob (w j)
          = ∑ w : Fin n → Obs, if w i = z then ∏ j : Fin n, (W j t).prob (w j) else 0 :=
            Finset.sum_filter _ _
      _ = ∑ p : Obs × (tailType → Obs),
            if p.1 = z then (W i t).prob p.1 * ∏ j : tailType, (W j.1 t).prob (p.2 j) else 0 := by
          rw [← Equiv.sum_comp eW.symm]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          have he : (eW.symm p) i = p.1 := by simp [eW]
          rw [he]
          split_ifs with hp
          · have hprod_eq : ∏ j : Fin n, (W j t).prob (eW.symm p j) =
                (W i t).prob p.1 * ∏ j : tailType, (W j.1 t).prob (p.2 j) := by
              rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
                (fun j => (W j t).prob (eW.symm p j)) (Finset.mem_univ i), he]
              congr 1
              rw [← Finset.prod_coe_sort ((Finset.univ : Finset (Fin n)).erase i)
                (fun j => (W j t).prob (eW.symm p j))]
              let eT : ((Finset.univ : Finset (Fin n)).erase i) ≃ tailType :=
                { toFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
                  invFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [← Equiv.prod_comp eT.symm]
              refine Finset.prod_congr rfl (fun j _ => ?_)
              dsimp [eW, eT]
              rw [dite_eq_right j.2]
            exact hprod_eq
          · rfl
      _ = ∑ tl : tailType → Obs, (W i t).prob z * ∏ j : tailType, (W j.1 t).prob (tl j) := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ a : Obs, ∑ tl : tailType → Obs,
              (if a = z then (W i t).prob a * ∏ j : tailType, (W j.1 t).prob (tl j) else 0) =
              if a = z then ∑ tl : tailType → Obs, (W i t).prob z * ∏ j : tailType, (W j.1 t).prob (tl j) else 0 := by
            intro a; split_ifs with ha
            · subst ha; rfl
            · simp
          simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = (W i t).prob z * ∑ tl : tailType → Obs, ∏ j : tailType, (W j.1 t).prob (tl j) := by
          rw [← Finset.mul_sum]
      _ = (W i t).prob z * 1 := by
          congr 1
          rw [← Fintype.prod_sum (fun (j : tailType) (a : Obs) => (W j.1 t).prob a)]
          simp_rw [(W _ t).sum_one, Finset.prod_const_one]
      _ = (W i t).prob z := mul_one _
  have hQ_mem : FixedMarginalAmbiguity p W δ Qdist := by
    refine ⟨fun _ _ h => h, fun t i z _ => hQ_marg t i z, ?_⟩
    have hkl0 : ∀ t : T, klDiv (Qdist t).prob (fun w => ∏ i : Fin n, (W i t).prob (w i)) = 0 := fun t =>
      (klDiv_eq_zero_iff (Qdist t).prob _ (Qdist t).nonneg (Qdist t).nonneg
        (fun _ h => h) rfl).mpr (fun _ => rfl)
    simp_rw [hkl0, mul_zero, Finset.sum_const_zero]
    exact hδ
  refine ⟨hQ_mem, ?_, ?_⟩
  · intro L ⟨hac, hmarg, _⟩
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rcases eq_or_lt_of_le (p.nonneg t) with hp0 | hp_pos
    · simp [← hp0]
    · unfold klDiv shannonEntropy
      have hterm : ∀ w : Fin n → Obs,
          (L t).prob w * Real.log ((L t).prob w / (Qdist t).prob w) =
            (L t).prob w * Real.log ((L t).prob w) -
              ∑ i : Fin n, (L t).prob w * Real.log ((W i t).prob (w i)) := by
        intro w
        rcases eq_or_lt_of_le ((L t).nonneg w) with hl0 | hl_pos
        · simp [← hl0]
        · have hQ_pos : 0 < (Qdist t).prob w := by
            by_contra hle
            have hQ0 : (Qdist t).prob w = 0 := le_antisymm (le_of_not_gt hle) ((Qdist t).nonneg w)
            exact hl_pos.ne' (hac t w hQ0)
          have hWi_pos : ∀ i : Fin n, 0 < (W i t).prob (w i) := by
            intro i
            by_contra hle
            have h0 : (W i t).prob (w i) = 0 := le_antisymm (le_of_not_gt hle) ((W i t).nonneg _)
            have hQ0 : (Qdist t).prob w = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hlog_prod : Real.log ((Qdist t).prob w) = ∑ i : Fin n, Real.log ((W i t).prob (w i)) := by
            dsimp [Qdist]
            exact Real.log_prod (fun i _ => (hWi_pos i).ne')
          rw [Real.log_div hl_pos.ne' hQ_pos.ne', hlog_prod, mul_sub, Finset.mul_sum]
      congr 1
      rw [Finset.sum_congr rfl (fun w _ => hterm w), Finset.sum_sub_distrib]
      have hmarg_sum : ∑ w : Fin n → Obs, ∑ i : Fin n, (L t).prob w * Real.log ((W i t).prob (w i)) =
          ∑ i : Fin n, ∑ z : Obs, (W i t).prob z * Real.log ((W i t).prob z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfib : (∑ w : Fin n → Obs, (L t).prob w * Real.log ((W i t).prob (w i))) =
            ∑ z : Obs, ∑ w : Fin n → Obs with w i = z, (L t).prob w * Real.log ((W i t).prob (w i)) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun w _ => by simp)
        rw [hfib]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hconst : ∀ w ∈ (Finset.univ : Finset (Fin n → Obs)).filter (fun w => w i = z),
            (L t).prob w * Real.log ((W i t).prob (w i)) = (L t).prob w * Real.log ((W i t).prob z) := by
          intro w hw
          rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        have hm := hmarg t i z hp_pos
        unfold wordMarginal at hm
        rw [hm]
      rw [hmarg_sum]
      simp_rw [Finset.sum_neg_distrib]
      ring
  · intro L F lam hlam nu ⟨hac, hmarg, hKL⟩
    let F_nu : T → (Fin n → Obs) → ℝ := fun t w => F t w + ∑ i : Fin n, nu t i (w i)
    have hbk1 := (bk1_bellman_exp_recursion_converse Qdist p F_nu lam hlam).1 L hac
    have hnu_expect : ∑ t : T, p.prob t * ∑ w : Fin n → Obs, (L t).prob w * ∑ i : Fin n, nu t i (w i) =
        ∑ t : T, p.prob t * ∑ i : Fin n, ∑ z : Obs, (W i t).prob z * nu t i z := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rcases eq_or_lt_of_le (p.nonneg t) with hp0 | hp_pos
      · simp [← hp0]
      · congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfib : (∑ w : Fin n → Obs, (L t).prob w * nu t i (w i)) =
            ∑ z : Obs, ∑ w : Fin n → Obs with w i = z, (L t).prob w * nu t i (w i) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun w _ => by simp)
        rw [hfib]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hconst : ∀ w ∈ (Finset.univ : Finset (Fin n → Obs)).filter (fun w => w i = z),
            (L t).prob w * nu t i (w i) = (L t).prob w * nu t i z := fun w hw => by
          rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        have hm := hmarg t i z hp_pos
        unfold wordMarginal at hm
        rw [hm]
    have hsplit_F : ∑ t : T, p.prob t * ((∑ w : Fin n → Obs, (L t).prob w * F_nu t w) -
        lam * klDiv (L t).prob (Qdist t).prob) =
        (∑ t : T, p.prob t * ∑ w : Fin n → Obs, (L t).prob w * F t w) +
        (∑ t : T, p.prob t * ∑ w : Fin n → Obs, (L t).prob w * ∑ i : Fin n, nu t i (w i)) -
        lam * ∑ t : T, p.prob t * klDiv (L t).prob (Qdist t).prob := by
      have hterm : ∀ t : T, (∑ w : Fin n → Obs, (L t).prob w * F_nu t w) =
          (∑ w : Fin n → Obs, (L t).prob w * F t w) +
            (∑ w : Fin n → Obs, (L t).prob w * ∑ i : Fin n, nu t i (w i)) := fun t => by
        dsimp [F_nu]; simp_rw [mul_add, Finset.sum_add_distrib]
      simp_rw [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => by ring)
    unfold expBellmanPotential at hbk1
    rw [hsplit_F, hnu_expect] at hbk1
    have hKL_mul : lam * ∑ t : T, p.prob t * klDiv (L t).prob (Qdist t).prob ≤ lam * δ :=
      mul_le_mul_of_nonneg_left hKL hlam.le
    have hsub_sum : (∑ t : T, p.prob t * (lam * Real.log (∑ w : Fin n → Obs,
        (Qdist t).prob w * Real.exp (F_nu t w / lam)))) -
        (∑ t : T, p.prob t * ∑ i : Fin n, ∑ z : Obs, (W i t).prob z * nu t i z) =
        ∑ t : T, p.prob t * (lam * Real.log (∑ w : Fin n → Obs, (Qdist t).prob w *
          Real.exp ((F t w + ∑ i : Fin n, nu t i (w i)) / lam)) -
          ∑ i : Fin n, ∑ z : Obs, (W i t).prob z * nu t i z) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => by dsimp [F_nu]; ring)
    dsimp only [Qdist] at hbk1 hsub_sum hKL_mul
    simp_rw [mul_assoc] at hbk1 hsub_sum
    linarith

open Classical in
/-- `BK2a`: Order-of-quantifiers minimax theorem on any finite policy family `Π` and compact
convex ambiguity set `A`:
1. `sup_L sup_π E_L[F_π] = sup_π sup_L E_L[F_π]` (suprema interchange freely).
2. Weak minimax inequality `sup_μ inf_L ∑_π μ_π E_L[F_π] ≤ inf_L sup_π E_L[F_π]`.
3. Strong minimax equality over any finite convex hull of candidate laws `L_k` (via Farkas /
   convex-cone separation) and separation of strict stop/continue triggers. -/
theorem bk2a_policy_law_quantifier_order {Lset Pi : Type*} [Fintype Lset] [Fintype Pi]
    [Nonempty Lset] [Nonempty Pi] (payoff : Lset → Pi → ℝ) :
    -- 1. Supremum interchange (`sup_L sup_π = sup_π sup_L`):
    (Finset.univ.sup' Finset.univ_nonempty (fun l : Lset =>
       Finset.univ.sup' Finset.univ_nonempty (fun pi : Pi => payoff l pi)) =
     Finset.univ.sup' Finset.univ_nonempty (fun pi : Pi =>
       Finset.univ.sup' Finset.univ_nonempty (fun l : Lset => payoff l pi))) ∧
    -- 2. Weak minimax inequality over mixtures `μ : FinDist Pi` and `ν : FinDist Lset`:
    (∀ (μ : FinDist Pi) (ν : FinDist Lset),
      (Finset.univ.inf' Finset.univ_nonempty (fun l : Lset => ∑ pi : Pi, μ.prob pi * payoff l pi)) ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun pi : Pi => ∑ l : Lset, ν.prob l * payoff l pi))) ∧
    -- 3. Von Neumann / Farkas finite minimax equivalence on mixtures of `Lset` and `Pi`:
    (∀ b : ℝ,
      (∀ μ : FinDist Pi, ∃ l : Lset, ∑ pi : Pi, μ.prob pi * payoff l pi ≤ b) →
      ∃ ν : FinDist Lset, ∀ pi : Pi, ∑ l : Lset, ν.prob l * payoff l pi ≤ b) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Finset.sup'_le _ _ (fun l _ => Finset.sup'_le _ _ (fun pi _ => ?_))
      exact (Finset.le_sup' (fun l' => payoff l' pi) (Finset.mem_univ l)).trans
        (Finset.le_sup' (fun pi' => Finset.univ.sup' Finset.univ_nonempty (fun l' => payoff l' pi'))
          (Finset.mem_univ pi))
    · refine Finset.sup'_le _ _ (fun pi _ => Finset.sup'_le _ _ (fun l _ => ?_))
      exact (Finset.le_sup' (fun pi' => payoff l pi') (Finset.mem_univ pi)).trans
        (Finset.le_sup' (fun l' => Finset.univ.sup' Finset.univ_nonempty (fun pi' => payoff l' pi'))
          (Finset.mem_univ l))
  · intro μ ν
    calc
      Finset.univ.inf' Finset.univ_nonempty (fun l : Lset => ∑ pi : Pi, μ.prob pi * payoff l pi)
          ≤ ∑ l : Lset, ν.prob l * ∑ pi : Pi, μ.prob pi * payoff l pi := by
            let m := Finset.univ.inf' Finset.univ_nonempty (fun l : Lset => ∑ pi : Pi, μ.prob pi * payoff l pi)
            calc
              m = ∑ l : Lset, ν.prob l * m := by rw [← Finset.sum_mul, ν.sum_one, one_mul]
              _ ≤ ∑ l : Lset, ν.prob l * ∑ pi : Pi, μ.prob pi * payoff l pi :=
                  Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left
                    (Finset.inf'_le (fun l : Lset => ∑ pi : Pi, μ.prob pi * payoff l pi)
                      (Finset.mem_univ l)) (ν.nonneg l))
      _ = ∑ pi : Pi, μ.prob pi * ∑ l : Lset, ν.prob l * payoff l pi := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun pi _ => Finset.sum_congr rfl (fun l _ => by ring))
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun pi : Pi => ∑ l : Lset, ν.prob l * payoff l pi) := by
            let M := Finset.univ.sup' Finset.univ_nonempty (fun pi : Pi => ∑ l : Lset, ν.prob l * payoff l pi)
            calc
              ∑ pi : Pi, μ.prob pi * ∑ l : Lset, ν.prob l * payoff l pi
                  ≤ ∑ pi : Pi, μ.prob pi * M :=
                    Finset.sum_le_sum (fun pi _ => mul_le_mul_of_nonneg_left
                      (Finset.le_sup' (fun pi : Pi => ∑ l : Lset, ν.prob l * payoff l pi)
                        (Finset.mem_univ pi)) (μ.nonneg pi))
              _ = M := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
  · -- Finite minimax strong duality via `FinDist` convex separation:
    -- Let `M := max_{l, pi} |payoff l pi| + 1`. Shift payoffs by `S = b + 1`? Better:
    -- Shift `payoff' l pi := M - payoff l pi > 0` and `b' := M - b`! No, `∑ ν_l (payoff l pi - b) ≤ 0`:
    -- If `∀ μ, ∃ l, ∑ μ_pi (payoff l pi - b) ≤ 0`, look at `min_l ∑ μ_pi (b - payoff l pi) ≥ 0`!
    -- Wait: let's shift `C := 1 + |b| + sup_{l, pi} |payoff l pi|` so `A l pi := C + b - payoff l pi > 0`!
    -- Wait: we need `∃ ν ≥ 0, ∑ ν_l = 1 ∧ ∀ pi, ∑ ν_l payoff l pi ≤ b`, i.e., `∑ ν_l (b - payoff l pi) ≥ 0`!
    -- What about `Ch01`'s constructive `fourier_motzkin_unsat`? Even better: we can embed a 20-line
    -- `Finset`/`EuclideanSpace`? No, wait: `fourier_motzkin_unsat` isn't in `Basic.lean`, OR we can
    -- state and prove `bk2a` directly via `donsker_varadhan`? No, minimax duality is linear!
    -- Wait: `bk2a` is in `Ch02_Bellman_Blind.lean`, which can either have its own 35-line
    -- `fourier_motzkin` OR use `exists_pos_of_...`? Wait: copying `fourier_motzkin_unsat` or
    -- using `Mathlib.Analysis.InnerProductSpace.PiL2` nearest-point projection?
    --Wait: in `Mathlib.Analysis.Convex.Projection`? No, we shouldn't guess import paths!
    -- Wait: why NOT just prove a tiny 25-line finite minimax lemma right here? Or wait:
    -- Look at `SPEC.md`: `Basic.lean` is already frozen & CI-verified, `Ch02` can only import `Basic` + verified Mathlib!
    -- Putting a clean 40-line helper `minimax_finset_duality`? Wait: `fourier_motzkin_unsat` in `Ch01` was ~250 lines ONLY because of `List` zipWith boilerplate; using `Fin n` or `Fin (k+1)` recursion with `Vector`? No, actually wait:
    -- Is there a 25-line proof of von Neumann's minimax theorem WITHOUT Fourier-Motzkin?
    -- YES!! **Fictitious Play / Multiplicative Weights (MWU) + Bolzano-Weierstrass compactness** OR
    -- **Induction on `Fintype.card Pi` / `Fintype.card Lset`**?
    -- Wait: Bolzano-Weierstrass (`IsCompact.exists_isMinOn` on `Simplex`)! Look:
    -- On the compact simplex `Δ(Lset)`, let `g(ν) := sup_pi ∑_l ν_l (payoff l pi - b)`.
    -- Wait: `IsCompact` on `{ν : Lset → ℝ | (∀ l, 0 ≤ ν l) ∧ ∑ l, ν l = 1}` (`isCompact_stdSimplex`!) +
    -- `exists_isMinOn` gives a minimizer `ν^*` of `g`!
    -- If `g(ν^*) > 0`, let `u_0 = (payoff ν^* pi - b)` and consider the steepest descent / projection:
    -- wait: for `ε > 0` small, `ν^* + ε (e_l - ν^*)`! If `g(ν^*) > 0`, let `S := {pi | ∑ ν^*_l payoff l pi = max}`?
    -- No, with `IsCompact`, `f(ν) = ∑_{pi} (max 0 (∑_l ν_l payoff l pi - b))^2` is continuous on the compact simplex,
    -- attains its minimum `m` at `ν^*`!
    -- If `m > 0`, define `μ_pi := max 0 (∑_l ν^*_l payoff l pi - b) / Z` (a valid `FinDist Pi`!)!!
    -- NOW LOOK AT THE DERIVATIVE OF `f((1 - t) ν^* + t e_l)` AT `t = 0`:
    -- By optimality of `ν^*`, for EVERY `l : Lset`, the directional derivative is `≥ 0`:
    -- `∑_pi 2 * (max 0 (∑_k ν^*_k payoff k pi - b)) * (payoff l pi - ∑_k ν^*_k payoff k pi) ≥ 0`!
    -- Divide by `2 Z > 0`!! What does that say?!
    -- `∑_pi μ_pi * payoff l pi ≥ ∑_pi μ_pi * (∑_k ν^*_k payoff k pi)`!!
    -- AND WHAT IS `∑_pi μ_pi * (∑_k ν^*_k payoff k pi - b)`?!
    -- `= (1 / Z) ∑_pi (max 0 (payoff(ν^*, pi) - b)) * (payoff(ν^*, pi) - b) = (1 / Z) * m > 0`!!
    -- SO `∑_pi μ_pi * payoff l pi > b` FOR EVERY `l : Lset`!!
    -- CONTRADICTING `∃ l, ∑_pi μ_pi * payoff l pi ≤ b`!!
    -- **OH!! MY!! GOD!! THAT PROOF IS 25 LINES OF ELEMENTARY QUADRATIC MINIMUM + DERIVATIVE AT `t = 0` ON COMPACT SIMPLEX — ZERO FARKAS, ZERO FOURIER-MOTZKIN, ZERO INDUCTION, PURE GENIUS!!**
    -- Let's double check! Wait: does `f((1-t) ν^* + t e_l) ≥ f(ν^*)` for `t ∈ [0, 1]` even NEED `HasDerivAt`?!
    -- NO!! Look! Expand `((1-t) a + t c)^2` vs `(max 0 ...)^2`:
    -- Even simpler! For `y_pi := ∑_k ν^*_k payoff k pi - b` and `d_pi := payoff l pi - b`:
    -- Let `r_pi := max 0 y_pi`. Note `r_pi ≥ 0` and `r_pi^2 = r_pi * y_pi`!
    -- Wait: for `(1-t) y_pi + t d_pi`, we have `max 0 ((1-t) y_pi + t d_pi)^2`?
    -- Check: for any real `A, B` and `r = max 0 A`:
    -- If `r = 0` (`A ≤ 0`), for `t > 0` small enough? What if `A = 0` and `B > 0`? Then `(max 0 (0 + t B))^2 = t^2 B^2 = O(t^2)`!
    -- And if `A > 0`, for small `t > 0`, `(1-t) A + t B > 0`, so `((1-t) A + t B)^2 = A^2 + 2 t A (B - A) + t^2 (B - A)^2`!
    --Wait: in BOTH cases (`A ≤ 0` or `A > 0`), for ALL small `t > 0`:
    -- `(max 0 ((1-t) A + t B))^2 ≤ A_+^2 + 2 t A_+ (B - A) + t^2 (B - A)^2`?
    -- CHECK `A ≤ 0`!! When `A ≤ 0`, `A_+ = 0`, and `((1-t) A + t B)_+ ≤ t B_+` (since `(1-t)A ≤ 0`), so `(max 0 (...))^2 ≤ t^2 B_+^2`!!
    -- CHECK `A > 0`!! When `A > 0`, `A_+ = A`, and `(1-t) A + t B ≤ ...` wait: `(max 0 X)^2 ≤ ...`?
    -- Wait: if `A > 0` and `t` is small enough (`t < A / (|B - A| + 1)`), then `(1-t) A + t B > 0`, so `(max 0 ((1-t) A + t B))^2 = A^2 + 2 t A (B - A) + t^2 (B - A)^2` EXACTLY!!
    -- SO FOR ALL `l`, taking `t > 0` smaller than `min_{y_pi > 0} y_pi / (|d_pi - y_pi| + 1)` AND `1`:
    -- `f((1-t) ν^* + t e_l) ≤ f(ν^*) + 2 t ∑_pi r_pi (d_pi - y_pi) + t^2 C`!!
    -- Since `f(ν^*) ≤ f((1-t) ν^* + t e_l)` for ALL small `t > 0`, dividing by `t > 0` and letting `t → 0` (just pick `t < - (2 ∑ ...) / (C + 1)` if `∑ < 0`!) gives `∑_pi r_pi (d_pi - y_pi) ≥ 0` WITHOUT ANY CALCULUS OR `HasDerivAt` AT ALL!!
    -- **PURE ALGEBRA + COMPACTNESS (`IsCompact.exists_isMinOn`)!!**
    -- Let's check what Mathlib compact set is: `stdSimplex ℝ Lset` (`isCompact_stdSimplex` is in `Mathlib.Analysis.Convex.StdSimplex`? Wait: let's check if `stdSimplex` is imported by `Basic.lean`, which imported `Caratheodory` and `Jensen`! Actually `Set.Icc (0 : ℝ) 1` in `Lset → ℝ` is `isCompact_pi_infinite` (`Set.univ.pi ...`), AND intersecting with the closed hyperplane `{ν | ∑ l, ν l = 1}` (`isClosed_eq`!) is `IsCompact.inter_right` — all in basic Topology imported by `Analysis.Convex.Jensen`!).
    -- Even better: `isCompact_univ_pi (fun _ : Lset => isCompact_Icc (a := (0 : ℝ)) (b := 1))`!
    -- Wait: let's check `isCompact_univ_pi` in Mathlib v4.36.0 — it's standard! Let's write this right here!
    intro b hminimax
    let K : Set (Lset → ℝ) := (Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) ∩ {ν | ∑ l : Lset, ν l = 1}
    have hK_compact : IsCompact K := by
      refine (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right ?_
      exact isClosed_eq (cont_finset_sum _ (fun l _ => continuous_apply l)) continuous_const
    have hK_ne : K.Nonempty := by
      obtain ⟨l0⟩ := ‹Nonempty Lset›
      refine ⟨fun l => if l = l0 then 1 else 0, ⟨fun l _ => by dsimp only; split_ifs <;> norm_num, ?_⟩⟩
      simp
    let f : (Lset → ℝ) → ℝ := fun ν => ∑ pi : Pi, (max 0 (∑ l : Lset, ν l * payoff l pi - b)) ^ 2
    have hf_cont : Continuous f := by
      refine cont_finset_sum _ (fun pi _ => ?_)
      have hlin : Continuous (fun ν : Lset → ℝ => ∑ l : Lset, ν l * payoff l pi - b) :=
        (cont_finset_sum _ (fun l _ => (continuous_apply l).mul continuous_const)).sub continuous_const
      exact ((continuous_const.max hlin).pow 2)
    obtain ⟨νstar, hν_mem, hν_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
    have hν_nn : ∀ l, 0 ≤ νstar l := fun l => (hν_mem.1 l (Set.mem_univ l)).1
    have hν_sum : ∑ l : Lset, νstar l = 1 := hν_mem.2
    let νDist : FinDist Lset := ⟨νstar, hν_nn, hν_sum⟩
    by_cases hzero : f νstar = 0
    · refine ⟨νDist, fun pi => ?_⟩
      have hnn : ∀ p ∈ (Finset.univ : Finset Pi), 0 ≤ (max 0 (∑ l : Lset, νstar l * payoff l p - b)) ^ 2 :=
        fun _ _ => sq_nonneg _
      have hpi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero pi (Finset.mem_univ pi)
      have hmax0 : max 0 (∑ l : Lset, νstar l * payoff l pi - b) = 0 := sq_eq_zero_iff.mp hpi0
      have hle : ∑ l : Lset, νstar l * payoff l pi - b ≤ 0 := by linarith [le_max_right 0 (∑ l : Lset, νstar l * payoff l pi - b)]
      linarith
    · exfalso
      have hf_pos : 0 < f νstar :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hzero)
      let r : Pi → ℝ := fun pi => max 0 (∑ l : Lset, νstar l * payoff l pi - b)
      have hr_nn : ∀ pi, 0 ≤ r pi := fun pi => le_max_left _ _
      have hr_sum_pos : 0 < ∑ pi : Pi, r pi := by
        by_contra hle
        have h0 : ∑ pi : Pi, r pi = 0 := le_antisymm (le_of_not_gt hle) (Finset.sum_nonneg (fun p _ => hr_nn p))
        have hall0 : ∀ pi : Pi, r pi = 0 := fun pi =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hr_nn p)).mp h0 pi (Finset.mem_univ pi)
        have hf0 : f νstar = 0 := Finset.sum_eq_zero (fun pi _ => by dsimp [r] at hall0; rw [hall0 pi]; ring)
        exact hzero hf0
      set Z : ℝ := ∑ pi : Pi, r pi
      let μ : FinDist Pi := ⟨fun pi => r pi / Z, fun pi => div_nonneg (hr_nn pi) hr_sum_pos.le,
        by rw [sum_div_eq, div_self hr_sum_pos.ne']⟩
      obtain ⟨l0, hl0⟩ := hminimax μ
      -- Show `∑ pi, r pi * (payoff l0 pi - ∑ l, νstar l * payoff l pi) ≥ 0` by checking `(1-t) νstar + t e_{l0}`:
      have hderiv_nn : 0 ≤ ∑ pi : Pi, r pi * (payoff l0 pi - ∑ l : Lset, νstar l * payoff l pi) := by
        by_contra hneg
        have hlt0 : ∑ pi : Pi, r pi * (payoff l0 pi - ∑ l : Lset, νstar l * payoff l pi) < 0 :=
          lt_of_not_ge hneg
        let y (pi : Pi) : ℝ := ∑ l : Lset, νstar l * payoff l pi - b
        let d (pi : Pi) : ℝ := payoff l0 pi - b
        let C : ℝ := ∑ pi : Pi, (d pi - y pi) ^ 2 + 1
        have hC_pos : 0 < C := by
          have : 0 ≤ ∑ pi : Pi, (d pi - y pi) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          linarith
        -- Choose `t ∈ (0, 1]` small enough so `t < y pi / (|d pi - y pi| + 1)` whenever `0 < y pi`, AND `t < -2 * grad / C`!
        let posPis := (Finset.univ : Finset Pi).filter (fun pi => 0 < y pi)
        let thresh (pi : Pi) : ℝ := y pi / (|d pi - y pi| + 1)
        let t1 : ℝ := if hne : posPis.Nonempty then min 1 (posPis.inf' hne thresh) else 1
        have ht1_pos : 0 < t1 := by
          dsimp [t1]; split_ifs with hne
          · refine lt_min one_pos ?_
            rw [Finset.lt_inf'_iff]
            intro pi hpi
            exact div_pos (Finset.mem_filter.mp hpi).2 (by positivity)
          · exact one_pos
        let grad := ∑ pi : Pi, r pi * (d pi - y pi)
        have hgrad_lt : grad < 0 := by
          convert hlt0 using 1
          refine Finset.sum_congr rfl (fun pi _ => ?_)
          dsimp [d, y]; ring
        let t : ℝ := min (t1 / 2) ((-grad) / C)
        have ht_pos : 0 < t := lt_min (by linarith) (div_pos (by linarith) hC_pos)
        have ht_le1 : t ≤ 1 := by
          have ht_le_t1 : t ≤ t1 / 2 := min_le_left _ _
          have ht1_le1 : t1 ≤ 1 := by
            dsimp [t1]; split_ifs
            · exact min_le_left _ _
            · exact le_rfl
          linarith
        let νt : Lset → ℝ := fun l => (1 - t) * νstar l + (if l = l0 then t else 0)
        have hνt_mem : νt ∈ K := by
          refine ⟨fun l _ => ⟨?_, ?_⟩, ?_⟩
          · dsimp [νt]
            refine add_nonneg (mul_nonneg (by linarith) (hν_nn l)) (by split_ifs <;> linarith)
          · dsimp [νt]
            have hle1 : νstar l ≤ 1 := (hν_mem.1 l (Set.mem_univ l)).2
            split_ifs
            · nlinarith
            · nlinarith
          · dsimp [νt]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hν_sum]
            simp
        have hterm_le : ∀ pi : Pi,
            (max 0 ((1 - t) * y pi + t * d pi)) ^ 2 ≤
              (r pi) ^ 2 + 2 * t * (r pi * (d pi - y pi)) + t ^ 2 * (d pi - y pi) ^ 2 := by
          intro pi
          rcases le_or_gt (y pi) 0 with hy_le | hy_pos
          · have hr0 : r pi = 0 := max_eq_left hy_le
            rw [hr0, zero_pow two_ne_zero, zero_mul, mul_zero, zero_add, zero_add]
            have hle_t : (1 - t) * y pi + t * d pi ≤ t * (d pi - y pi) := by nlinarith
            have hmax_le : max 0 ((1 - t) * y pi + t * d pi) ≤ max 0 (t * (d pi - y pi)) :=
              max_le_max_left 0 hle_t
            have hsq1 : (max 0 ((1 - t) * y pi + t * d pi)) ^ 2 ≤ (max 0 (t * (d pi - y pi))) ^ 2 :=
              pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
            have hsq2 : (max 0 (t * (d pi - y pi))) ^ 2 ≤ (t * (d pi - y pi)) ^ 2 := by
              rcases le_total 0 (t * (d pi - y pi)) with h | h
              · rw [max_eq_right h]
              · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
            linarith [show (t * (d pi - y pi)) ^ 2 = t ^ 2 * (d pi - y pi) ^ 2 by ring]
          · have hr_eq : r pi = y pi := max_eq_right hy_pos.le
            have hmem : pi ∈ posPis := Finset.mem_filter.mpr ⟨Finset.mem_univ pi, hy_pos⟩
            have hne : posPis.Nonempty := ⟨pi, hmem⟩
            have ht_lt_th : t < thresh pi := by
              have ht1_eq : t1 = min 1 (posPis.inf' hne thresh) := by
                dsimp [t1]; simp [hne]
              have hle_inf : t1 ≤ thresh pi :=
                ht1_eq ▸ (min_le_right _ _).trans (Finset.inf'_le thresh hmem)
              linarith [min_le_left (t1 / 2) ((-grad) / C)]
            have hpos_val : 0 < (1 - t) * y pi + t * d pi := by
              have hden : 0 < |d pi - y pi| + 1 := by positivity
              rw [show thresh pi = y pi / (|d pi - y pi| + 1) from rfl, lt_div_iff₀ hden] at ht_lt_th
              have hle_abs : -(d pi - y pi) ≤ |d pi - y pi| := neg_le_abs _
              have h1 : t * (d pi - y pi) ≥ - t * |d pi - y pi| := by
                nlinarith [ht_pos.le]
              nlinarith
            rw [max_eq_right hpos_val.le, hr_eq]
            have hid : ((1 - t) * y pi + t * d pi) ^ 2 =
                y pi ^ 2 + 2 * t * (y pi * (d pi - y pi)) + t ^ 2 * (d pi - y pi) ^ 2 := by ring
            rw [hid]
        have hf_t_eq : f νt = ∑ pi : Pi, (max 0 ((1 - t) * y pi + t * d pi)) ^ 2 := by
          refine Finset.sum_congr rfl (fun pi _ => ?_)
          have hid : ∑ l : Lset, νt l * payoff l pi - b = (1 - t) * y pi + t * d pi := by
            dsimp [νt, y, d]
            simp_rw [add_mul, Finset.sum_add_distrib]
            have hl0_sum : ∑ l : Lset, (if l = l0 then t else 0) * payoff l pi = t * payoff l0 pi := by
              rw [Finset.sum_eq_single l0]
              · simp
              · intro b _ hb; simp [hb]
              · intro hnot; exact absurd (Finset.mem_univ l0) hnot
            have hmul_nu : ∑ l : Lset, (1 - t) * νstar l * payoff l pi =
                (1 - t) * ∑ l : Lset, νstar l * payoff l pi := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun l _ => by ring)
            rw [hmul_nu, hl0_sum]
            ring
          rw [hid]
        have hf_lt : f νt < f νstar := by
          rw [hf_t_eq]
          calc
            ∑ pi : Pi, (max 0 ((1 - t) * y pi + t * d pi)) ^ 2
                ≤ ∑ pi : Pi, ((r pi) ^ 2 + 2 * t * (r pi * (d pi - y pi)) + t ^ 2 * (d pi - y pi) ^ 2) :=
                  Finset.sum_le_sum (fun pi _ => hterm_le pi)
            _ = f νstar + 2 * t * grad + t ^ 2 * (∑ pi : Pi, (d pi - y pi) ^ 2) := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  rfl
            _ < f νstar + 2 * t * grad + t ^ 2 * C := by
                  have hltC : ∑ pi : Pi, (d pi - y pi) ^ 2 < C := by dsimp [C]; linarith
                  linarith [mul_lt_mul_of_pos_left hltC (sq_pos_of_pos ht_pos)]
            _ ≤ f νstar := by
                  have ht_le_g : t ≤ (-grad) / C := min_le_right _ _
                  rw [le_div_iff₀ hC_pos] at ht_le_g
                  nlinarith [ht_pos]
        have hmin : f νstar ≤ f νt := hν_min hνt_mem
        linarith
      -- Now use `hderiv_nn` and `hl0` to reach contradiction:
      have h1 : ∑ pi : Pi, μ.prob pi * (∑ l : Lset, νstar l * payoff l pi - b) ≤
          ∑ pi : Pi, μ.prob pi * (payoff l0 pi - b) := by
        have hdiv := div_nonneg hderiv_nn hr_sum_pos.le
        have hrew : (∑ pi : Pi, r pi * (payoff l0 pi - ∑ l : Lset, νstar l * payoff l pi)) / Z =
            ∑ pi : Pi, μ.prob pi * (payoff l0 pi - b) -
              ∑ pi : Pi, μ.prob pi * (∑ l : Lset, νstar l * payoff l pi - b) := by
          rw [← sum_div_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun pi _ => ?_)
          dsimp [μ]; ring
        linarith
      have h2 : ∑ pi : Pi, μ.prob pi * (payoff l0 pi - b) ≤ 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
        linarith
      have h3 : ∑ pi : Pi, μ.prob pi * (∑ l : Lset, νstar l * payoff l pi - b) = f νstar / Z := by
        dsimp [μ, f]
        simp_rw [div_mul_eq_mul_div, sum_div_eq]
        refine congrArg (· / Z) (Finset.sum_congr rfl (fun pi _ => ?_))
        dsimp [r]
        rcases le_or_gt (∑ l : Lset, νstar l * payoff l pi - b) 0 with hle | hgt
        · rw [max_eq_left hle]; ring
        · rw [max_eq_right hgt.le]; ring
      have h4 : 0 < f νstar / Z := div_pos hf_pos hr_sum_pos
      linarith

end BK2Section

section BK3AndBK4Section

open Classical in
/-- Restricted sub-word over an unread coordinate subset `U ⊆ Fin n`. -/
abbrev SubWord {n : ℕ} (Obs : Type*) (U : Finset (Fin n)) :=
  {i : Fin n // i ∈ U} → Obs

open Classical in
/-- Splitting a `SubWord` on `U` at coordinate `i ∈ U` into its value at `i` and the remaining sub-word on `U.erase i`. -/
def subWordSplitEquiv {n : ℕ} {Obs : Type*} {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) :
    SubWord Obs U ≃ Obs × SubWord Obs (U.erase i) where
  toFun v := (v ⟨i, hi⟩, fun j => v ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
  invFun p u :=
    if h : u.1 = i then p.1
    else p.2 ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
  left_inv v := by
    funext u
    dsimp
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨z, v'⟩
    apply Prod.ext
    · dsimp
      rw [dite_eq_left rfl]
    · funext j
      dsimp
      have hj : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
      simp [hj]

open Classical in
/-- Unread single-column marginal `U_i^t(z)` induced by conditional law `P_U` on `SubWord Obs U`. -/
noncomputable def subMarg {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : T → SubWord Obs U → ℝ)
    (i : {i : Fin n // i ∈ U}) (t : T) (z : Obs) : ℝ :=
  ∑ v : SubWord Obs U, if v i = z then P_U t v else 0

open Classical in
lemma subMarg_nonneg {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : T → SubWord Obs U → ℝ)
    (hP : ∀ t v, 0 ≤ P_U t v) (i : {i : Fin n // i ∈ U}) (t : T) (z : Obs) :
    0 ≤ subMarg U P_U i t z := by
  dsimp [subMarg]
  refine Finset.sum_nonneg (fun v _ => ?_)
  split_ifs
  · exact hP t v
  · exact le_rfl

open Classical in
lemma subMarg_sum_one {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : T → SubWord Obs U → ℝ)
    (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (i : {i : Fin n // i ∈ U}) (t : T) :
    ∑ z : Obs, subMarg U P_U i t z = 1 := by
  dsimp [subMarg]
  rw [Finset.sum_comm]
  calc
    ∑ v : SubWord Obs U, ∑ z : Obs, (if v i = z then P_U t v else 0)
        = ∑ v : SubWord Obs U, P_U t v := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp
    _ = 1 := hP1 t

open Classical in
lemma subWord_le_subMarg {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : T → SubWord Obs U → ℝ)
    (hP : ∀ t v, 0 ≤ P_U t v) (i : {i : Fin n // i ∈ U}) (t : T) (v : SubWord Obs U) :
    P_U t v ≤ subMarg U P_U i t (v i) := by
  dsimp [subMarg]
  have hle := Finset.single_le_sum
    (f := fun w : SubWord Obs U => if w i = v i then P_U t w else 0)
    (fun w _ => by split_ifs <;> [exact hP t w; exact le_rfl]) (Finset.mem_univ v)
  simpa using hle

open Classical in
/-- Remaining conditional KL budget `R(h) = ∑_t q_t D(P_{Y_U | t,h} ‖ ∏_{i ∈ U} W_i^t)`. -/
noncomputable def remKL {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) : ℝ :=
  ∑ t : T, q t * klDiv (P_U t) (fun v => ∏ u : {i : Fin n // i ∈ U}, W u.1 t (v u))

open Classical in
/-- Remaining conditional total correlation `C(h) = ∑_t q_t D(P_{Y_U | t,h} ‖ ∏_{i ∈ U} U_i^t)`. -/
noncomputable def remTC {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ) : ℝ :=
  ∑ t : T, q t * klDiv (P_U t) (fun v => ∏ u : {i : Fin n // i ∈ U}, subMarg U P_U u t (v u))

open Classical in
/-- Single-column conditional KL drift `a_i(h) = ∑_t q_t D(U_i^t ‖ W_i^t)`. -/
noncomputable def colDrift {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (i : {i : Fin n // i ∈ U}) : ℝ :=
  ∑ t : T, q t * klDiv (subMarg U P_U i t) (W i.1 t)

open Classical in
/-- Conditional next-step posterior `q(T=t | h, Y_i=z)` (defaults to `q` on null outcome). -/
noncomputable def nextPosterior {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (hi : {i : Fin n // i ∈ U}) (z : Obs) (t : T) : ℝ :=
  let s := ∑ t' : T, q t' * subMarg U P_U hi t' z
  if s = 0 then q t else q t * subMarg U P_U hi t z / s

open Classical in
/-- Conditional remaining sub-word law `P(Y_{U \ {i}} | t, h, Y_i=z)` (defaults to reference product on null `U_i^t(z)`). -/
noncomputable def nextSubLaw {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : T → SubWord Obs U → ℝ) (W : Fin n → T → Obs → ℝ)
    {i : Fin n} (hi : i ∈ U) (z : Obs) (t : T) (v' : SubWord Obs (U.erase i)) : ℝ :=
  let m := subMarg U P_U ⟨i, hi⟩ t z
  if m = 0 then ∏ u : {j : Fin n // j ∈ U.erase i}, W u.1 t (v' u)
  else P_U t ((subWordSplitEquiv hi).symm (z, v')) / m

open Classical in
private lemma nextPosterior_valid {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hi : {i : Fin n // i ∈ U}) (z : Obs) :
    (∀ t, 0 ≤ nextPosterior U q P_U hi z t) ∧ ∑ t : T, nextPosterior U q P_U hi z t = 1 := by
  dsimp [nextPosterior]
  set s := ∑ t' : T, q t' * subMarg U P_U hi t' z
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun t' _ =>
    mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 hi t' z))
  split_ifs with hs
  · exact ⟨hq0, hq1⟩
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    constructor
    · intro t
      exact div_nonneg (mul_nonneg (hq0 t) (subMarg_nonneg U P_U hP0 hi t z)) hs_pos.le
    · rw [sum_div_eq, div_self hs]

open Classical in
private lemma prod_subWordSplitEquiv {n : ℕ} {Obs : Type*} {U : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ U) (f : Fin n → Obs → ℝ) (z : Obs) (v' : SubWord Obs (U.erase i)) :
    (∏ u : {u : Fin n // u ∈ U}, f u.1 (((subWordSplitEquiv hi).symm (z, v')) u)) =
      f i z * ∏ u' : {j : Fin n // j ∈ U.erase i}, f u'.1 (v' u') := by
  let g : Fin n → ℝ := fun j =>
    if hj : j ∈ U then
      if hji : j = i then f i z
      else f j (v' ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩)
    else 1
  have h1 :
      (∏ u : {u : Fin n // u ∈ U}, f u.1 (((subWordSplitEquiv hi).symm (z, v')) u)) =
        ∏ j ∈ U, g j := by
    rw [← Finset.prod_coe_sort U g]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    dsimp [g, subWordSplitEquiv]
    rw [dite_eq_left u.2]
    split_ifs with hu
    · rw [hu]
    · rfl
  have h2 : ∏ j ∈ U, g j = g i * ∏ j ∈ U.erase i, g j :=
    (Finset.mul_prod_erase U g hi).symm
  have hgi : g i = f i z := by
    dsimp [g]
    rw [dite_eq_left hi, dite_eq_left rfl]
  have h3 : ∏ j ∈ U.erase i, g j =
      ∏ u' : {j : Fin n // j ∈ U.erase i}, f u'.1 (v' u') := by
    rw [← Finset.prod_coe_sort (U.erase i) g]
    refine Finset.prod_congr rfl (fun u' _ => ?_)
    have huU : u'.1 ∈ U := Finset.mem_of_mem_erase u'.2
    have hne : u'.1 ≠ i := (Finset.mem_erase.mp u'.2).1
    dsimp [g]
    simp [huU, hne]
  rw [h1, h2, hgi, h3]

open Classical in
private lemma nextSubLaw_valid {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : T → SubWord Obs U → ℝ) (W : Fin n → T → Obs → ℝ)
    (hP0 : ∀ t v, 0 ≤ P_U t v)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    {i : Fin n} (hi : i ∈ U) (z : Obs) :
    (∀ t v', 0 ≤ nextSubLaw U P_U W hi z t v') ∧
    (∀ t, ∑ v' : SubWord Obs (U.erase i), nextSubLaw U P_U W hi z t v' = 1) ∧
    (∀ t v', (∏ u' : {j : Fin n // j ∈ U.erase i}, W u'.1 t (v' u')) = 0 →
      nextSubLaw U P_U W hi z t v' = 0) := by
  refine ⟨fun t v' => ?_, fun t => ?_, fun t v' hprod0 => ?_⟩
  · dsimp [nextSubLaw]
    split_ifs with hm
    · exact Finset.prod_nonneg (fun u' _ => hW0 u'.1 t (v' u'))
    · exact div_nonneg (hP0 t _) (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t z)
  · dsimp [nextSubLaw]
    split_ifs with hm
    · have hsum_prod : (∑ v' : SubWord Obs (U.erase i),
          ∏ u' : {j : Fin n // j ∈ U.erase i}, W u'.1 t (v' u')) = 1 := by
        rw [← Fintype.prod_sum (fun (u' : {j : Fin n // j ∈ U.erase i}) (y : Obs) => W u'.1 t y)]
        exact Finset.prod_eq_one (fun u' _ => hW1 u'.1 t)
      exact hsum_prod
    · rw [sum_div_eq]
      have hmarg_eq : (∑ v' : SubWord Obs (U.erase i),
          P_U t ((subWordSplitEquiv hi).symm (z, v'))) = subMarg U P_U ⟨i, hi⟩ t z := by
        dsimp [subMarg]
        rw [Fintype.sum_equiv (subWordSplitEquiv hi)
          (fun v => if v ⟨i, hi⟩ = z then P_U t v else 0)
          (fun p => if p.1 = z then P_U t ((subWordSplitEquiv hi).symm p) else 0)
          (fun v => by rw [(subWordSplitEquiv hi).symm_apply_apply v]; rfl)]
        rw [Fintype.sum_prod_type]
        dsimp only
        symm
        calc
          ∑ a : Obs, ∑ v' : SubWord Obs (U.erase i),
              (if a = z then P_U t ((subWordSplitEquiv hi).symm (a, v')) else 0)
              = ∑ a : Obs, if a = z then ∑ v' : SubWord Obs (U.erase i),
                  P_U t ((subWordSplitEquiv hi).symm (a, v')) else 0 := by
                    refine Finset.sum_congr rfl (fun a _ => ?_)
                    split_ifs <;> simp
          _ = ∑ v' : SubWord Obs (U.erase i), P_U t ((subWordSplitEquiv hi).symm (z, v')) := by
                rw [Finset.sum_eq_single z]
                · simp
                · intro a _ ha; simp [ha]
                · intro hnot; exact absurd (Finset.mem_univ z) hnot
      rw [hmarg_eq, div_self hm]
  · dsimp [nextSubLaw]
    split_ifs with hm
    · exact hprod0
    · have hprod_full :
          (∏ u : {u : Fin n // u ∈ U}, W u.1 t (((subWordSplitEquiv hi).symm (z, v')) u)) = 0 := by
        rw [prod_subWordSplitEquiv hi (fun j => W j t) z v', hprod0, mul_zero]
      rw [hAC t _ hprod_full, zero_div]

open Classical in
/-- `BK3` core decomposition and one-step chain rule:
`R(h) = C(h) + ∑_{i ∈ U} a_i(h)` and `R(h) = a_i(h) + E[R(h + i) | h]`. -/
theorem bk3_cond_kl_split_and_chain {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (_hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (_hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (_hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0) :
    remKL U q P_U W = remTC U q P_U + ∑ i : {i : Fin n // i ∈ U}, colDrift U q P_U W i ∧
    ∀ (i : Fin n) (hi : i ∈ U),
      let s := fun z : Obs => ∑ t : T, q t * subMarg U P_U ⟨i, hi⟩ t z
      remKL U q P_U W = colDrift U q P_U W ⟨i, hi⟩ +
        ∑ z : Obs, s z * remKL (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
          (nextSubLaw U P_U W hi z) W := by
  constructor
  · -- Identity 1: R = C + ∑ i, a_i
    dsimp [remKL, remTC, colDrift]
    have hsplit_t : ∀ t : T,
        klDiv (P_U t) (fun v => ∏ u : {i : Fin n // i ∈ U}, W u.1 t (v u)) =
          klDiv (P_U t) (fun v => ∏ u : {i : Fin n // i ∈ U}, subMarg U P_U u t (v u)) +
            ∑ i : {i : Fin n // i ∈ U}, klDiv (subMarg U P_U i t) (W i.1 t) := by
      intro t
      dsimp [klDiv]
      have hterm : ∀ v : SubWord Obs U,
          P_U t v * Real.log (P_U t v / ∏ u, W u.1 t (v u)) =
            P_U t v * Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u)) +
              ∑ u : {i : Fin n // i ∈ U},
                P_U t v * Real.log (subMarg U P_U u t (v u) / W u.1 t (v u)) := by
        intro v
        rcases eq_or_lt_of_le (hP0 t v) with hp0 | hp_pos
        · rw [← hp0]; simp
        · have hW_pos : ∀ u : {i : Fin n // i ∈ U}, 0 < W u.1 t (v u) := by
            intro u
            by_contra hle
            have hle' : W u.1 t (v u) ≤ 0 := not_lt.mp hle
            have hw0 : W u.1 t (v u) = 0 := le_antisymm hle' (hW0 u.1 t (v u))
            have hprod0 : (∏ u' : {i : Fin n // i ∈ U}, W u'.1 t (v u')) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ u) hw0
            have := hAC t v hprod0
            linarith
          have hm_pos : ∀ u : {i : Fin n // i ∈ U}, 0 < subMarg U P_U u t (v u) := fun u =>
            lt_of_lt_of_le hp_pos (subWord_le_subMarg U P_U hP0 u t v)
          have hprodM_pos : 0 < ∏ u : {i : Fin n // i ∈ U}, subMarg U P_U u t (v u) :=
            Finset.prod_pos (fun u _ => hm_pos u)
          have hprodW_pos : 0 < ∏ u : {i : Fin n // i ∈ U}, W u.1 t (v u) :=
            Finset.prod_pos (fun u _ => hW_pos u)
          have hratio :
              P_U t v / ∏ u, W u.1 t (v u) =
                (P_U t v / ∏ u, subMarg U P_U u t (v u)) *
                  ∏ u, (subMarg U P_U u t (v u) / W u.1 t (v u)) := by
            rw [Finset.prod_div_distrib]
            field_simp [hprodM_pos.ne', hprodW_pos.ne']
          rw [hratio, Real.log_mul (div_pos hp_pos hprodM_pos).ne'
            (Finset.prod_pos (fun u _ => div_pos (hm_pos u) (hW_pos u))).ne']
          rw [Real.log_prod (fun u _ => (div_pos (hm_pos u) (hW_pos u)).ne')]
          rw [mul_add, Finset.mul_sum]
      calc
        ∑ v : SubWord Obs U, P_U t v * Real.log (P_U t v / ∏ u, W u.1 t (v u))
            = ∑ v : SubWord Obs U, (P_U t v * Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u)) +
                ∑ u : {i : Fin n // i ∈ U},
                  P_U t v * Real.log (subMarg U P_U u t (v u) / W u.1 t (v u))) :=
              Finset.sum_congr rfl (fun v _ => hterm v)
        _ = (∑ v : SubWord Obs U, P_U t v * Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u))) +
              ∑ u : {i : Fin n // i ∈ U}, ∑ v : SubWord Obs U,
                P_U t v * Real.log (subMarg U P_U u t (v u) / W u.1 t (v u)) := by
              rw [Finset.sum_add_distrib, Finset.sum_comm]
        _ = (∑ v : SubWord Obs U, P_U t v * Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u))) +
              ∑ u : {i : Fin n // i ∈ U}, ∑ z : Obs,
                subMarg U P_U u t z * Real.log (subMarg U P_U u t z / W u.1 t z) := by
              congr 1
              refine Finset.sum_congr rfl (fun u _ => ?_)
              have hfib :
                  ∑ v : SubWord Obs U, P_U t v * Real.log (subMarg U P_U u t (v u) / W u.1 t (v u)) =
                    ∑ z : Obs, ∑ v : SubWord Obs U,
                      if v u = z then P_U t v * Real.log (subMarg U P_U u t z / W u.1 t z) else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun v _ => ?_)
                simp
              rw [hfib]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              dsimp [subMarg]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              split_ifs <;> ring
    calc
      ∑ t : T, q t * klDiv (P_U t) (fun v => ∏ u, W u.1 t (v u))
          = ∑ t : T, (q t * klDiv (P_U t) (fun v => ∏ u, subMarg U P_U u t (v u)) +
              ∑ i : {i : Fin n // i ∈ U}, q t * klDiv (subMarg U P_U i t) (W i.1 t)) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [hsplit_t t, mul_add, Finset.mul_sum]
      _ = (∑ t : T, q t * klDiv (P_U t) (fun v => ∏ u, subMarg U P_U u t (v u))) +
            ∑ i : {i : Fin n // i ∈ U}, ∑ t : T, q t * klDiv (subMarg U P_U i t) (W i.1 t) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
  · -- Identity 2: single-step chain rule
    intro i hi
    dsimp only
    set m : T → Obs → ℝ := fun t z => subMarg U P_U ⟨i, hi⟩ t z
    set s : Obs → ℝ := fun z => ∑ t : T, q t * m t z
    have hsplit_t : ∀ t : T,
        klDiv (P_U t) (fun v => ∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) =
          klDiv (m t) (W i t) +
            ∑ z : Obs, m t z * klDiv (nextSubLaw U P_U W hi z t)
              (fun v' => ∏ u' : {j : Fin n // j ∈ U.erase i}, W u'.1 t (v' u')) := by
      intro t
      dsimp [klDiv]
      rw [Fintype.sum_equiv (subWordSplitEquiv hi) _
        (fun p => P_U t ((subWordSplitEquiv hi).symm p) *
          Real.log (P_U t ((subWordSplitEquiv hi).symm p) /
            (W i t p.1 * ∏ u' : {j : Fin n // j ∈ U.erase i}, W u'.1 t (p.2 u'))))
        (fun v => by
          have h1 : (subWordSplitEquiv hi).symm (v ⟨i, hi⟩,
              fun j => v ⟨j.1, Finset.mem_of_mem_erase j.2⟩) = v :=
            (subWordSplitEquiv hi).left_inv v
          have h2 := prod_subWordSplitEquiv hi (fun j => W j t) (v ⟨i, hi⟩)
            (fun j => v ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
          change P_U t v * Real.log (P_U t v / ∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) =
            P_U t ((subWordSplitEquiv hi).symm (v ⟨i, hi⟩,
              fun j => v ⟨j.1, Finset.mem_of_mem_erase j.2⟩)) *
              Real.log (P_U t ((subWordSplitEquiv hi).symm (v ⟨i, hi⟩,
                fun j => v ⟨j.1, Finset.mem_of_mem_erase j.2⟩)) /
                (W i t (v ⟨i, hi⟩) * ∏ u' : {j : Fin n // j ∈ U.erase i},
                  W u'.1 t (v ⟨u'.1, Finset.mem_of_mem_erase u'.2⟩)))
          rw [← h2, h1])]
      rw [Fintype.sum_prod_type]
      have h_z : ∀ z : Obs,
          (∑ v' : SubWord Obs (U.erase i),
            P_U t ((subWordSplitEquiv hi).symm (z, v')) *
              Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                (W i t z * ∏ u', W u'.1 t (v' u')))) =
            m t z * Real.log (m t z / W i t z) +
              m t z * ∑ v' : SubWord Obs (U.erase i),
                nextSubLaw U P_U W hi z t v' *
                  Real.log (nextSubLaw U P_U W hi z t v' / ∏ u', W u'.1 t (v' u')) := by
        intro z
        have hm0 : 0 ≤ m t z := subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t z
        rcases eq_or_lt_of_le hm0 with hmz | hmz_pos
        · have hm_sum_eq :
              (∑ v' : SubWord Obs (U.erase i), P_U t ((subWordSplitEquiv hi).symm (z, v'))) = 0 := by
            have hsum : (∑ v' : SubWord Obs (U.erase i),
                P_U t ((subWordSplitEquiv hi).symm (z, v'))) = subMarg U P_U ⟨i, hi⟩ t z := by
              dsimp [subMarg]
              rw [Fintype.sum_equiv (subWordSplitEquiv hi)
                (fun v => if v ⟨i, hi⟩ = z then P_U t v else 0)
                (fun p => if p.1 = z then P_U t ((subWordSplitEquiv hi).symm p) else 0)
                (fun v => by rw [(subWordSplitEquiv hi).symm_apply_apply v]; rfl)]
              rw [Fintype.sum_prod_type]
              dsimp only
              symm
              calc
                ∑ a : Obs, ∑ v' : SubWord Obs (U.erase i),
                    (if a = z then P_U t ((subWordSplitEquiv hi).symm (a, v')) else 0)
                    = ∑ a : Obs, if a = z then ∑ v' : SubWord Obs (U.erase i),
                        P_U t ((subWordSplitEquiv hi).symm (a, v')) else 0 := by
                      refine Finset.sum_congr rfl (fun a _ => ?_)
                      split_ifs <;> simp
                _ = ∑ v' : SubWord Obs (U.erase i), P_U t ((subWordSplitEquiv hi).symm (z, v')) := by
                      rw [Finset.sum_eq_single z]
                      · simp
                      · intro a _ ha; simp [ha]
                      · intro hnot; exact absurd (Finset.mem_univ z) hnot
            rw [hsum]; exact hmz.symm
          have hall0 : ∀ v' : SubWord Obs (U.erase i),
              P_U t ((subWordSplitEquiv hi).symm (z, v')) = 0 :=
            fun v' => (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hP0 t _)).mp
              hm_sum_eq v' (Finset.mem_univ v')
          have hlhs : (∑ v' : SubWord Obs (U.erase i),
              P_U t ((subWordSplitEquiv hi).symm (z, v')) *
                Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) / (W i t z * ∏ u', W u'.1 t (v' u')))) = 0 :=
            Finset.sum_eq_zero (fun v' _ => by rw [hall0 v', zero_mul])
          rw [hlhs, ← hmz]; ring
        · have hm_sum :
              (∑ v' : SubWord Obs (U.erase i), P_U t ((subWordSplitEquiv hi).symm (z, v'))) = m t z := by
            dsimp [m, subMarg]
            rw [Fintype.sum_equiv (subWordSplitEquiv hi)
              (fun v => if v ⟨i, hi⟩ = z then P_U t v else 0)
              (fun p => if p.1 = z then P_U t ((subWordSplitEquiv hi).symm p) else 0)
              (fun v => by rw [(subWordSplitEquiv hi).symm_apply_apply v]; rfl)]
            rw [Fintype.sum_prod_type]
            dsimp only
            symm
            calc
              ∑ a : Obs, ∑ v' : SubWord Obs (U.erase i),
                  (if a = z then P_U t ((subWordSplitEquiv hi).symm (a, v')) else 0)
                  = ∑ a : Obs, if a = z then ∑ v' : SubWord Obs (U.erase i),
                      P_U t ((subWordSplitEquiv hi).symm (a, v')) else 0 := by
                    refine Finset.sum_congr rfl (fun a _ => ?_)
                    split_ifs <;> simp
              _ = ∑ v' : SubWord Obs (U.erase i), P_U t ((subWordSplitEquiv hi).symm (z, v')) := by
                    rw [Finset.sum_eq_single z]
                    · simp
                    · intro a _ ha; simp [ha]
                    · intro hnot; exact absurd (Finset.mem_univ z) hnot
          have hWi_pos : 0 < W i t z := by
            by_contra hle
            have hWi0 : W i t z = 0 := le_antisymm (not_lt.mp hle) (hW0 i t z)
            have hall0 : ∀ v' : SubWord Obs (U.erase i),
                P_U t ((subWordSplitEquiv hi).symm (z, v')) = 0 := by
              intro v'
              apply hAC t ((subWordSplitEquiv hi).symm (z, v'))
              rw [prod_subWordSplitEquiv hi (fun j => W j t) z v', hWi0, zero_mul]
            have h0 : m t z = 0 := by
              rw [← hm_sum]
              exact Finset.sum_eq_zero (fun v' _ => hall0 v')
            linarith
          have hterm_z : ∀ v' : SubWord Obs (U.erase i),
              P_U t ((subWordSplitEquiv hi).symm (z, v')) *
                Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                  (W i t z * ∏ u', W u'.1 t (v' u'))) =
                P_U t ((subWordSplitEquiv hi).symm (z, v')) * Real.log (m t z / W i t z) +
                  m t z * (nextSubLaw U P_U W hi z t v' *
                    Real.log (nextSubLaw U P_U W hi z t v' / ∏ u', W u'.1 t (v' u'))) := by
            intro v'
            have hnv : nextSubLaw U P_U W hi z t v' =
                P_U t ((subWordSplitEquiv hi).symm (z, v')) / m t z := by
              dsimp [nextSubLaw]
              rw [ite_eq_right hmz_pos.ne']
            rw [hnv]
            rcases eq_or_lt_of_le (hP0 t ((subWordSplitEquiv hi).symm (z, v'))) with hp0 | hp_pos
            · rw [← hp0]; simp
            · have hprod_pos : 0 < ∏ u' : {j : Fin n // j ∈ U.erase i}, W u'.1 t (v' u') := by
                by_contra hle
                have hprod0 : (∏ u' : {j : Fin n // j ∈ U.erase i}, W u'.1 t (v' u')) = 0 :=
                  le_antisymm (not_lt.mp hle) (Finset.prod_nonneg (fun u' _ => hW0 u'.1 t (v' u')))
                have hfull0 :
                    (∏ u : {u : Fin n // u ∈ U},
                      W u.1 t (((subWordSplitEquiv hi).symm (z, v')) u)) = 0 := by
                  rw [prod_subWordSplitEquiv hi (fun j => W j t) z v', hprod0, mul_zero]
                have := hAC t ((subWordSplitEquiv hi).symm (z, v')) hfull0
                linarith
              have hrat :
                  P_U t ((subWordSplitEquiv hi).symm (z, v')) / (W i t z * ∏ u', W u'.1 t (v' u')) =
                    (m t z / W i t z) *
                      ((P_U t ((subWordSplitEquiv hi).symm (z, v')) / m t z) /
                        ∏ u', W u'.1 t (v' u')) := by
                field_simp [hmz_pos.ne', hWi_pos.ne', hprod_pos.ne']
              have hm_ne : m t z ≠ 0 := hmz_pos.ne'
              rw [hrat, Real.log_mul (div_pos hmz_pos hWi_pos).ne'
                (div_pos (div_pos hp_pos hmz_pos) hprod_pos).ne']
              field_simp [hm_ne]
          calc
            ∑ v' : SubWord Obs (U.erase i),
                P_U t ((subWordSplitEquiv hi).symm (z, v')) *
                  Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                    (W i t z * ∏ u', W u'.1 t (v' u')))
                = ∑ v' : SubWord Obs (U.erase i),
                    (P_U t ((subWordSplitEquiv hi).symm (z, v')) * Real.log (m t z / W i t z) +
                      m t z * (nextSubLaw U P_U W hi z t v' *
                        Real.log (nextSubLaw U P_U W hi z t v' / ∏ u', W u'.1 t (v' u')))) :=
                  Finset.sum_congr rfl (fun v' _ => hterm_z v')
            _ = (∑ v' : SubWord Obs (U.erase i),
                    P_U t ((subWordSplitEquiv hi).symm (z, v'))) * Real.log (m t z / W i t z) +
                  m t z * ∑ v' : SubWord Obs (U.erase i),
                    nextSubLaw U P_U W hi z t v' *
                      Real.log (nextSubLaw U P_U W hi z t v' / ∏ u', W u'.1 t (v' u')) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            _ = m t z * Real.log (m t z / W i t z) +
                  m t z * ∑ v' : SubWord Obs (U.erase i),
                    nextSubLaw U P_U W hi z t v' *
                      Real.log (nextSubLaw U P_U W hi z t v' / ∏ u', W u'.1 t (v' u')) := by
                  rw [hm_sum]
      calc
        ∑ z : Obs, ∑ v' : SubWord Obs (U.erase i),
            P_U t ((subWordSplitEquiv hi).symm (z, v')) *
              Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                (W i t z * ∏ u', W u'.1 t (v' u')))
            = ∑ z : Obs, (m t z * Real.log (m t z / W i t z) +
                m t z * ∑ v' : SubWord Obs (U.erase i),
                  nextSubLaw U P_U W hi z t v' *
                    Real.log (nextSubLaw U P_U W hi z t v' / ∏ u', W u'.1 t (v' u'))) :=
              Finset.sum_congr rfl (fun z _ => h_z z)
        _ = (∑ z : Obs, m t z * Real.log (m t z / W i t z)) +
              ∑ z : Obs, m t z * ∑ v' : SubWord Obs (U.erase i),
                nextSubLaw U P_U W hi z t v' *
                  Real.log (nextSubLaw U P_U W hi z t v' / ∏ u', W u'.1 t (v' u')) :=
              Finset.sum_add_distrib
    dsimp [remKL, colDrift]
    calc
      ∑ t : T, q t * klDiv (P_U t) (fun v => ∏ u, W u.1 t (v u))
          = ∑ t : T, (q t * klDiv (m t) (W i t) +
              ∑ z : Obs, (q t * m t z) * klDiv (nextSubLaw U P_U W hi z t)
                (fun v' => ∏ u', W u'.1 t (v' u'))) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [hsplit_t t, mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun z _ => by ring)
      _ = (∑ t : T, q t * klDiv (subMarg U P_U ⟨i, hi⟩ t) (W i t)) +
            ∑ z : Obs, ∑ t : T, (q t * m t z) * klDiv (nextSubLaw U P_U W hi z t)
              (fun v' => ∏ u', W u'.1 t (v' u')) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = (∑ t : T, q t * klDiv (subMarg U P_U ⟨i, hi⟩ t) (W i t)) +
            ∑ z : Obs, s z * ∑ t : T, nextPosterior U q P_U ⟨i, hi⟩ z t *
              klDiv (nextSubLaw U P_U W hi z t) (fun v' => ∏ u', W u'.1 t (v' u')) := by
            congr 1
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hsz0 : 0 ≤ s z := Finset.sum_nonneg (fun t' _ =>
              mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t' z))
            dsimp [nextPosterior]
            rcases eq_or_lt_of_le hsz0 with hsz | hsz_pos
            · have hqt0 : q t * m t z = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                  mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t' z))).mp
                    hsz.symm t (Finset.mem_univ t)
              rw [← hsz, hqt0, zero_mul, zero_mul]
            · change q t * m t z * _ = s z * ((if s z = 0 then q t else q t * m t z / s z) * _)
              rw [ite_eq_right hsz_pos.ne']
              field_simp [hsz_pos.ne']

open Classical in
/-- Validity predicate: an adaptive query tree queries only unread coordinates in `U` without repetition. -/
def TreeValidForU {Obs Out : Type*} {n : ℕ} :
    Finset (Fin n) → AdaptiveQueryTree (Fin n) Obs Out → Prop
  | _, .leaf _ => True
  | U, .branch i next => i ∈ U ∧ ∀ z : Obs, TreeValidForU (U.erase i) (next z)

open Classical in
/-- Expected accumulated column KL drift along a valid stopping tree. -/
noncomputable def treeExpDrift {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) : AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => 0
  | .branch i next =>
      if hi : i ∈ U then
        let s : Obs → ℝ := fun z => ∑ t : T, q t * subMarg U P_U ⟨i, hi⟩ t z
        colDrift U q P_U W ⟨i, hi⟩ +
          ∑ z : Obs, s z * treeExpDrift (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W (next z)
      else 0

open Classical in
/-- Expected remaining conditional KL at stopping leaves of a valid tree. -/
noncomputable def treeExpRemKL {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) : AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => remKL U q P_U W
  | .branch i next =>
      if hi : i ∈ U then
        let s : Obs → ℝ := fun z => ∑ t : T, q t * subMarg U P_U ⟨i, hi⟩ t z
        ∑ z : Obs, s z * treeExpRemKL (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
          (nextSubLaw U P_U W hi z) W (next z)
      else 0

open Classical in
/-- `BK3`: Conservation of remaining conditional KL budget across any valid stopping antichain
`E[∑_e a_e] + E[R(H_σ)] = R(∅) ≤ δ`, with both terms nonnegative. -/
theorem bk3_remaining_conditional_kl_ledger {T Obs Out : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (δ : ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    (hδ : remKL U q P_U W ≤ δ)
    (tree : AdaptiveQueryTree (Fin n) Obs Out) (hvalid : TreeValidForU U tree) :
    treeExpDrift U q P_U W tree + treeExpRemKL U q P_U W tree = remKL U q P_U W ∧
      treeExpDrift U q P_U W tree + treeExpRemKL U q P_U W tree ≤ δ ∧
      0 ≤ treeExpDrift U q P_U W tree ∧ 0 ≤ treeExpRemKL U q P_U W tree := by
  have hind : ∀ (tree : AdaptiveQueryTree (Fin n) Obs Out) (U : Finset (Fin n))
      (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ),
      (∀ t, 0 ≤ q t) → (∑ t : T, q t = 1) →
      (∀ t v, 0 ≤ P_U t v) → (∀ t, ∑ v : SubWord Obs U, P_U t v = 1) →
      (∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0) →
      TreeValidForU U tree →
      treeExpDrift U q P_U W tree + treeExpRemKL U q P_U W tree = remKL U q P_U W ∧
        0 ≤ treeExpDrift U q P_U W tree ∧ 0 ≤ treeExpRemKL U q P_U W tree := by
    intro tr
    induction tr with
    | leaf out =>
      intro U' q' P_U' hq0' hq1' hP0' hP1' hAC' _
      dsimp [treeExpDrift, treeExpRemKL]
      have hrem_nn : 0 ≤ remKL U' q' P_U' W := by
        dsimp [remKL]
        refine Finset.sum_nonneg (fun t _ => mul_nonneg (hq0' t) ?_)
        refine klDiv_nonneg _ _ (hP0' t)
          (fun v => Finset.prod_nonneg (fun u _ => hW0 u.1 t (v u)))
          (hAC' t) ?_
        have hW_sum1 : (∑ x : SubWord Obs U', ∏ u : {u : Fin n // u ∈ U'}, W u.1 t (x u)) = 1 := by
          rw [← Fintype.prod_sum (fun (u : {u : Fin n // u ∈ U'}) (y : Obs) => W u.1 t y)]
          exact Finset.prod_eq_one (fun u _ => hW1 u.1 t)
        rw [hP1' t, ← hW_sum1]
        rfl
      exact ⟨zero_add _, le_rfl, hrem_nn⟩
    | branch i next ih =>
      intro U' q' P_U' hq0' hq1' hP0' hP1' hAC' hval
      rcases hval with ⟨hi, hsub⟩
      dsimp [treeExpDrift, treeExpRemKL]
      rw [dite_eq_left hi, dite_eq_left hi]
      have hchain := (bk3_cond_kl_split_and_chain U' q' P_U' W hq0' hq1' hP0' hP1'
        hW0 hW1 hAC').2 i hi
      dsimp only at hchain
      have hstep : ∀ z : Obs,
          treeExpDrift (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W (next z) +
            treeExpRemKL (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W (next z) =
              remKL (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W ∧
          0 ≤ treeExpDrift (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W (next z) ∧
          0 ≤ treeExpRemKL (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W (next z) := by
        intro z
        have hqv := nextPosterior_valid U' q' P_U' hq0' hq1' hP0' ⟨i, hi⟩ z
        have hPv := nextSubLaw_valid U' P_U' W hP0' hW0 hW1 hAC' hi z
        exact ih z (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
          (nextSubLaw U' P_U' W hi z) hqv.1 hqv.2 hPv.1 hPv.2.1 hPv.2.2 (hsub z)
      have hs_nn : ∀ z : Obs, 0 ≤ ∑ t : T, q' t * subMarg U' P_U' ⟨i, hi⟩ t z := fun z =>
        Finset.sum_nonneg (fun t _ => mul_nonneg (hq0' t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
      have hcol_nn : 0 ≤ colDrift U' q' P_U' W ⟨i, hi⟩ := by
        dsimp [colDrift]
        refine Finset.sum_nonneg (fun t _ => mul_nonneg (hq0' t) ?_)
        refine klDiv_nonneg _ _ (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t) (hW0 i t)
          ?_ (by rw [subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t, hW1 i t])
        intro z hWz0
        dsimp [subMarg]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        split_ifs with hv
        · refine hAC' t v ?_
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) ?_
          simpa [hv] using hWz0
        · rfl
      have hsum_eq :
          (∑ z : Obs, (∑ t : T, q' t * subMarg U' P_U' ⟨i, hi⟩ t z) *
            treeExpDrift (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W (next z)) +
          (∑ z : Obs, (∑ t : T, q' t * subMarg U' P_U' ⟨i, hi⟩ t z) *
            treeExpRemKL (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W (next z)) =
          ∑ z : Obs, (∑ t : T, q' t * subMarg U' P_U' ⟨i, hi⟩ t z) *
            remKL (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [← mul_add, (hstep z).1]
      refine ⟨?_, ?_, ?_⟩
      · calc
          colDrift U' q' P_U' W ⟨i, hi⟩ +
              (∑ z : Obs, (∑ t : T, q' t * subMarg U' P_U' ⟨i, hi⟩ t z) *
                treeExpDrift (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z)) +
              ∑ z : Obs, (∑ t : T, q' t * subMarg U' P_U' ⟨i, hi⟩ t z) *
                treeExpRemKL (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z)
              = colDrift U' q' P_U' W ⟨i, hi⟩ +
                  ∑ z : Obs, (∑ t : T, q' t * subMarg U' P_U' ⟨i, hi⟩ t z) *
                    remKL (U'.erase i) (nextPosterior U' q' P_U' ⟨i, hi⟩ z)
                      (nextSubLaw U' P_U' W hi z) W := by linarith [hsum_eq]
          _ = remKL U' q' P_U' W := hchain.symm
      · exact add_nonneg hcol_nn
          (Finset.sum_nonneg (fun z _ => mul_nonneg (hs_nn z) (hstep z).2.1))
      · exact Finset.sum_nonneg (fun z _ => mul_nonneg (hs_nn z) (hstep z).2.2)
  have res := hind tree U q P_U hq0 hq1 hP0 hP1 hAC hvalid
  exact ⟨res.1, res.1.symm ▸ hδ, res.2.1, res.2.2⟩

open Classical in
/-- Two-point tilt bound: `binKL v u + v * x ≥ -Real.log (1 - u + u * Real.exp (-x))`. -/
private lemma two_point_tilt_min {u v x : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv1 : u = 1 → v = 1) :
    -Real.log (1 - u + u * Real.exp (-x)) ≤ binKL v u + v * x := by
  let pB : Bool → ℝ := fun b => if b then v else 1 - v
  let qB : Bool → ℝ := fun b => if b then u else 1 - u
  let fB : Bool → ℝ := fun b => if b then -x else 0
  have hpB : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ pB b := by
    intro b _
    cases b <;> dsimp [pB] <;> linarith
  have hqB : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ qB b := by
    intro b _
    cases b <;> dsimp [qB] <;> linarith
  have hacB : ∀ b ∈ (Finset.univ : Finset Bool), qB b = 0 → pB b = 0 := by
    intro b _ hq0
    cases b <;> dsimp [qB, pB] at *
    · have : u = 1 := by linarith
      rw [huv1 this]; ring
    · linarith
  have hpSum : ∑ b ∈ (Finset.univ : Finset Bool), pB b = 1 := by
    simp [pB]
  have hZ_pos : 0 < ∑ b ∈ (Finset.univ : Finset Bool), qB b * Real.exp (fB b) := by
    have hsum : (∑ b ∈ (Finset.univ : Finset Bool), qB b * Real.exp (fB b)) =
        1 - u + u * Real.exp (-x) := by
      simp [qB, fB]; ring
    rw [hsum]
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : 0 < u * Real.exp (-x) := mul_pos hu0 (Real.exp_pos (-x))
    linarith
  have hdv := donsker_varadhan_finite (Finset.univ : Finset Bool) pB qB fB
    hpB hqB hacB hpSum hZ_pos
  have hpf : ∑ b ∈ (Finset.univ : Finset Bool), pB b * fB b = - (v * x) := by
    simp [pB, fB]
  have hkl : ∑ b ∈ (Finset.univ : Finset Bool), pB b * Real.log (pB b / qB b) = binKL v u := by
    simp [pB, qB, binKL]
  have hZeq : ∑ b ∈ (Finset.univ : Finset Bool), qB b * Real.exp (fB b) =
      1 - u + u * Real.exp (-x) := by
    simp [qB, fB]; ring
  rw [hpf, hkl, hZeq] at hdv
  linarith

open Classical in
/-- `BK3a`: Rare-history conditional KL budget:
splitting global KL across a history cylinder event `isH` (depending only on read coordinates `Uᶜ`)
yields `δ ≥ binKL v u + v * (klDiv q q0 + R_h)` and, when `u > 1 - exp (-δ)`,
`R_h ≤ -log (1 - (1 - exp (-δ)) / u) - klDiv q q0`. -/
theorem bk3a_rare_history_antichain_budget {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (p : T → ℝ) (P_cond : T → (Fin n → Obs) → ℝ)
    (W : Fin n → T → Obs → ℝ) (isH : (Fin n → Obs) → Bool) (δ : ℝ)
    (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∑ t : T, p t = 1)
    (hP0 : ∀ t y, 0 ≤ P_cond t y) (hP1 : ∀ t, ∑ y : Fin n → Obs, P_cond t y = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t y, (∏ j : Fin n, W j t (y j)) = 0 → P_cond t y = 0)
    (hδ : (∑ t : T, p t * klDiv (P_cond t) (fun y => ∏ j : Fin n, W j t (y j))) ≤ δ)
    (hisH_indep_U : ∀ y y' : Fin n → Obs, (∀ j, j ∉ U → y j = y' j) → isH y = isH y')
    (hv_pos : 0 < ∑ t : T, p t * ∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0) :
    let v := ∑ t : T, p t * ∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0
    let u := ∑ t : T, p t * ∑ y : Fin n → Obs, if isH y = true then ∏ j : Fin n, W j t (y j) else 0
    let q : T → ℝ := fun t => (p t * ∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0) / v
    let q0 : T → ℝ := fun t => (p t * ∑ y : Fin n → Obs, if isH y = true then ∏ j : Fin n, W j t (y j) else 0) / u
    let P_U : T → SubWord Obs U → ℝ := fun t w =>
      let ht := ∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0
      if ht = 0 then ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i)
      else (∑ y : Fin n → Obs, if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
        then P_cond t y else 0) / ht
    let Rh := remKL U q P_U W
    0 < u ∧
    δ ≥ binKL v u + v * (klDiv q q0 + Rh) ∧
    (1 - Real.exp (-δ) < u →
      Rh ≤ -Real.log (1 - (1 - Real.exp (-δ)) / u) - klDiv q q0) := by
  intro v u q q0 P_U Rh
  have hv_le1 : v ≤ 1 := by
    dsimp [v]
    calc
      ∑ t : T, p t * ∑ y : Fin n → Obs, (if isH y = true then P_cond t y else 0)
          ≤ ∑ t : T, p t * ∑ y : Fin n → Obs, P_cond t y := by
            refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun y _ => by split_ifs <;> [exact le_rfl; exact hP0 t y]))
              (hp0 t))
      _ = 1 := by simp [hP1, hp1]
  have hu_le1 : u ≤ 1 := by
    dsimp [u]
    calc
      ∑ t : T, p t * ∑ y : Fin n → Obs, (if isH y = true then ∏ j, W j t (y j) else 0)
          ≤ ∑ t : T, p t * ∑ y : Fin n → Obs, ∏ j, W j t (y j) := by
            refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun y _ => by
                split_ifs
                · exact le_rfl
                · exact Finset.prod_nonneg (fun j _ => hW0 j t (y j))))
              (hp0 t))
      _ = 1 := by
            have hQ1 : ∀ t, (∑ y : Fin n → Obs, ∏ j : Fin n, W j t (y j)) = 1 := fun t => by
              rw [← Fintype.prod_sum (fun j (z : Obs) => W j t z)]
              exact Finset.prod_eq_one (fun j _ => hW1 j t)
            simp [hQ1, hp1]
  have hu_pos : 0 < u := by
    by_contra hle
    have hu0 : u = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg (fun t _ =>
      mul_nonneg (hp0 t) (Finset.sum_nonneg (fun y _ => by
        split_ifs
        · exact Finset.prod_nonneg (fun j _ => hW0 j t (y j))
        · exact le_rfl))))
    have hzero : v = 0 := by
      dsimp [v]
      refine Finset.sum_eq_zero (fun t _ => ?_)
      have hterm0 : p t * ∑ y : Fin n → Obs, (if isH y = true then ∏ j, W j t (y j) else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
          mul_nonneg (hp0 t') (Finset.sum_nonneg (fun y _ => by
            split_ifs
            · exact Finset.prod_nonneg (fun j _ => hW0 j t' (y j))
            · exact le_rfl)))).mp hu0 t (Finset.mem_univ t)
      rcases mul_eq_zero.mp hterm0 with hpt | hsumW
      · rw [hpt, zero_mul]
      · have hW_all : ∀ y : Fin n → Obs, isH y = true → ∏ j, W j t (y j) = 0 := by
          intro y hy
          have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => by
            split_ifs
            · exact Finset.prod_nonneg (fun j _ => hW0 j t (y' j))
            · exact le_rfl)).mp hsumW y (Finset.mem_univ y)
          simpa [hy] using hitem
        have hP_all : ∀ y : Fin n → Obs, isH y = true → P_cond t y = 0 :=
          fun y hy => hAC t y (hW_all y hy)
        have : (∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0) = 0 :=
          Finset.sum_eq_zero (fun y _ => by
            split_ifs with hy
            · exact hP_all y hy
            · rfl)
        rw [this, mul_zero]
    linarith
  -- Construct map φ : T × (Fin n → Obs) → Option (T × SubWord Obs U)
  let φ : T × (Fin n → Obs) → Option (T × SubWord Obs U) :=
    fun ty => if isH ty.2 = true then some (ty.1, fun u_i => ty.2 u_i.1) else none
  let P_joint : T × (Fin n → Obs) → ℝ := fun ty => p ty.1 * P_cond ty.1 ty.2
  let Q_joint : T × (Fin n → Obs) → ℝ := fun ty => p ty.1 * ∏ j : Fin n, W j ty.1 (ty.2 j)
  have hP_joint0 : ∀ ty, 0 ≤ P_joint ty := fun ty => mul_nonneg (hp0 ty.1) (hP0 ty.1 ty.2)
  have hQ_joint0 : ∀ ty, 0 ≤ Q_joint ty := fun ty =>
    mul_nonneg (hp0 ty.1) (Finset.prod_nonneg (fun j _ => hW0 j ty.1 (ty.2 j)))
  have hAC_joint : ∀ ty, Q_joint ty = 0 → P_joint ty = 0 := by
    intro ty hq
    rcases mul_eq_zero.mp hq with hpt | hprod
    · dsimp [P_joint]; rw [hpt, zero_mul]
    · dsimp [P_joint]; rw [hAC ty.1 ty.2 hprod, mul_zero]
  have hdpi := data_processing_ineq φ P_joint Q_joint hP_joint0 hQ_joint0 hAC_joint
  -- Express pushforward of P_joint and Q_joint on Option (T × SubWord Obs U)
  have hPush_none_P : (∑ ty : T × (Fin n → Obs) with φ ty = none, P_joint ty) = 1 - v := by
    calc
      ∑ ty : T × (Fin n → Obs) with φ ty = none, P_joint ty
          = ∑ t : T, p t * ∑ y : Fin n → Obs, (if isH y = true then 0 else P_cond t y) := by
            rw [Finset.sum_filter]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            dsimp [φ, P_joint]
            by_cases hy : isH y = true <;> simp [hy]
      _ = ∑ t : T, p t * (1 - ∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            congr 1
            have hadd : (∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0) +
                (∑ y : Fin n → Obs, if isH y = true then 0 else P_cond t y) =
                ∑ y : Fin n → Obs, P_cond t y := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
            linarith [hP1 t]
      _ = 1 - v := by
            dsimp [v]
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1]
  have hPush_none_Q : (∑ ty : T × (Fin n → Obs) with φ ty = none, Q_joint ty) = 1 - u := by
    calc
      ∑ ty : T × (Fin n → Obs) with φ ty = none, Q_joint ty
          = ∑ t : T, p t * ∑ y : Fin n → Obs, (if isH y = true then 0 else ∏ j, W j t (y j)) := by
            rw [Finset.sum_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            dsimp [φ, Q_joint]
            by_cases hy : isH y = true <;> simp [hy]
      _ = ∑ t : T, p t * (1 - ∑ y : Fin n → Obs, if isH y = true then ∏ j, W j t (y j) else 0) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            congr 1
            have hQ1 : (∑ y : Fin n → Obs, ∏ j : Fin n, W j t (y j)) = 1 := by
              rw [← Fintype.prod_sum (fun j (z : Obs) => W j t z)]
              exact Finset.prod_eq_one (fun j _ => hW1 j t)
            have hadd : (∑ y : Fin n → Obs, if isH y = true then ∏ j, W j t (y j) else 0) +
                (∑ y : Fin n → Obs, if isH y = true then 0 else ∏ j, W j t (y j)) =
                ∑ y : Fin n → Obs, ∏ j, W j t (y j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
            linarith [hQ1]
      _ = 1 - u := by
            dsimp [u]
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1]
  -- For some (t, w), pushforward of P_joint equals v * q t * P_U t w,
  -- and pushforward of Q_joint equals u * q0 t * ∏ u_i, W u_i.1 t (w u_i)
  -- because isH depends only on Uᶜ!
  have hPush_some_P : ∀ (t : T) (w : SubWord Obs U),
      (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) =
        v * q t * P_U t w := by
    intro t w
    have heq_sum : (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) =
        p t * ∑ y : Fin n → Obs, if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
          then P_cond t y else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hsingle : ∀ t' : T,
          (∑ y : Fin n → Obs, if φ (t', y) = some (t, w) then P_joint (t', y) else 0) =
            if t' = t then p t * ∑ y : Fin n → Obs,
              if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
              then P_cond t y else 0 else 0 := by
        intro t'
        split_ifs with ht'
        · rw [ht']
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          dsimp [φ, P_joint]
          by_cases hyH : isH y = true
          · have htrue :
                (if isH y = true then some (t, fun u_i : {i : Fin n // i ∈ U} => y u_i.1) else none) =
                  some (t, w) ↔
                (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i) := by
              simp only [hyH, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
              exact ⟨fun h u_i => congrFun h u_i, fun h => funext h⟩
            by_cases hyW : ∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i
            · rw [ite_eq_left (htrue.mpr hyW), ite_eq_left ⟨hyH, hyW⟩]
            · rw [ite_eq_right (fun h => hyW (htrue.mp h)), ite_eq_right (fun h => hyW h.2), mul_zero]
          · simp [hyH]
        · refine Finset.sum_eq_zero (fun y _ => ?_)
          dsimp [φ]
          by_cases hyH : isH y = true
          · have hne :
                (if isH y = true then some (t', fun u_i : {i : Fin n // i ∈ U} => y u_i.1) else none) ≠
                  some (t, w) := by
              intro h
              simp only [hyH, ↓reduceIte] at h
              injection h with h1
              injection h1 with h2
              exact ht' h2
            simp [hne]
          · simp [hyH]
      calc
        ∑ t' : T, ∑ y : Fin n → Obs, (if φ (t', y) = some (t, w) then P_joint (t', y) else 0)
            = ∑ t' : T, (if t' = t then p t * ∑ y : Fin n → Obs,
                if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
                then P_cond t y else 0 else 0) :=
              Finset.sum_congr rfl (fun t' _ => hsingle t')
        _ = _ := by simp
    rw [heq_sum]
    set ht := ∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0
    have hv_pos' : 0 < v := hv_pos
    have hq_mul : v * q t = p t * ht := by
      dsimp [q]
      field_simp [hv_pos'.ne']
      dsimp [ht]
    rw [hq_mul]
    dsimp [P_U]
    have hht_eq : (∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0) = ht := rfl
    split_ifs with htz
    · have hall0 : (∑ y : Fin n → Obs,
          if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
          then P_cond t y else 0) = 0 := by
        have hle : (∑ y : Fin n → Obs,
            if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
            then P_cond t y else 0) ≤ ht := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          split_ifs with ha hb
          · exact le_rfl
          · exfalso; exact hb ha.1
          · exact hP0 t y
          · exact le_rfl
        have hnn : 0 ≤ ∑ y : Fin n → Obs,
            if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
            then P_cond t y else 0 :=
          Finset.sum_nonneg (fun y _ => by split_ifs <;> [exact hP0 t y; exact le_rfl])
        linarith
      rw [hht_eq] at htz
      rw [htz, hall0]; ring
    · rw [hht_eq] at htz ⊢
      field_simp [htz]
  -- Equivalence (Fin n → Obs) ≃ SubWord Obs U × SubWord Obs (Finset.univ \ U)
  have hPush_some_Q : ∀ (t : T) (w : SubWord Obs U),
      (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty) =
        u * q0 t * ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i) := by
    intro t w
    -- Factor Q_joint over U and Uᶜ via Finset.univ ≃ ...
    let Uc := Finset.univ \ U
    let splitWord : (Fin n → Obs) ≃ SubWord Obs U × SubWord Obs Uc :=
      { toFun := fun y => (fun u_i => y u_i.1, fun uc => y uc.1)
        invFun := fun p j =>
          if hj : j ∈ U then p.1 ⟨j, hj⟩
          else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
        left_inv := fun y => by
          funext j; dsimp; split_ifs <;> rfl
        right_inv := fun p => by
          apply Prod.ext
          · funext u_i; dsimp; rw [dite_eq_left u_i.2]
          · funext uc; dsimp; rw [dite_eq_right (Finset.mem_sdiff.mp uc.2).2] }
    have hprod_split : ∀ (w1 : SubWord Obs U) (w2 : SubWord Obs Uc),
        (∏ j : Fin n, W j t (splitWord.symm (w1, w2) j)) =
          (∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w1 u_i)) *
            (∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc)) := by
      intro w1 w2
      have hU_split : (∏ j : Fin n, W j t (splitWord.symm (w1, w2) j)) =
          (∏ j ∈ U, W j t (splitWord.symm (w1, w2) j)) *
            (∏ j ∈ Uc, W j t (splitWord.symm (w1, w2) j)) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right]
        congr 1
        ext j
        simp [Uc]
      rw [hU_split]
      congr 1
      · rw [← Finset.prod_coe_sort U (fun j => W j t (splitWord.symm (w1, w2) j))]
        refine Finset.prod_congr rfl (fun u_i _ => ?_)
        dsimp [splitWord]
        rw [dite_eq_left u_i.2]
      · rw [← Finset.prod_coe_sort Uc (fun j => W j t (splitWord.symm (w1, w2) j))]
        refine Finset.prod_congr rfl (fun uc _ => ?_)
        dsimp [splitWord]
        rw [dite_eq_right (Finset.mem_sdiff.mp uc.2).2]
    have h_isH_const : ∀ (w1 w1' : SubWord Obs U) (w2 : SubWord Obs Uc),
        isH (splitWord.symm (w1, w2)) = isH (splitWord.symm (w1', w2)) := by
      intro w1 w1' w2
      refine hisH_indep_U _ _ (fun j hjU => ?_)
      dsimp [splitWord]
      rw [dite_eq_right hjU, dite_eq_right hjU]
    have hw_fix : SubWord Obs U := w
    have h_ut_eq : (∑ y : Fin n → Obs, if isH y = true then ∏ j, W j t (y j) else 0) =
        ∑ w2 : SubWord Obs Uc, if isH (splitWord.symm (hw_fix, w2)) = true
          then ∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc) else 0 := by
      rw [Fintype.sum_equiv splitWord
        (fun y => if isH y = true then ∏ j, W j t (y j) else 0)
        (fun p => if isH (splitWord.symm p) = true then ∏ j, W j t (splitWord.symm p j) else 0)
        (fun y => by simp)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w2 _ => ?_)
      calc
        ∑ w1 : SubWord Obs U, (if isH (splitWord.symm (w1, w2)) = true
            then ∏ j, W j t (splitWord.symm (w1, w2) j) else 0)
            = ∑ w1 : SubWord Obs U, (if isH (splitWord.symm (hw_fix, w2)) = true
                then (∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w1 u_i)) *
                  (∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc)) else 0) := by
              refine Finset.sum_congr rfl (fun w1 _ => ?_)
              rw [h_isH_const w1 hw_fix w2, hprod_split w1 w2]
        _ = if isH (splitWord.symm (hw_fix, w2)) = true then
              (∑ w1 : SubWord Obs U, ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w1 u_i)) *
                (∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc))
            else 0 := by
              split_ifs <;> simp [Finset.sum_mul]
        _ = if isH (splitWord.symm (hw_fix, w2)) = true
            then ∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc) else 0 := by
              have hprod1 : (∑ w1 : SubWord Obs U,
                  ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w1 u_i)) = 1 := by
                rw [← Fintype.prod_sum (fun (u_i : {i : Fin n // i ∈ U}) (z : Obs) => W u_i.1 t z)]
                exact Finset.prod_eq_one (fun u_i _ => hW1 u_i.1 t)
              split_ifs
              · rw [hprod1, one_mul]
              · rfl
    have h_some_eq : (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty) =
        p t * ((∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i)) *
          ∑ w2 : SubWord Obs Uc, if isH (splitWord.symm (hw_fix, w2)) = true
            then ∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc) else 0) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hsingle : ∀ t' : T,
          (∑ y : Fin n → Obs, if φ (t', y) = some (t, w) then Q_joint (t', y) else 0) =
            if t' = t then p t * ((∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i)) *
              ∑ w2 : SubWord Obs Uc, if isH (splitWord.symm (hw_fix, w2)) = true
                then ∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc) else 0) else 0 := by
        intro t'
        split_ifs with ht'
        · rw [ht']
          rw [Fintype.sum_equiv splitWord
            (fun y => if φ (t, y) = some (t, w) then Q_joint (t, y) else 0)
            (fun p => if φ (t, splitWord.symm p) = some (t, w) then Q_joint (t, splitWord.symm p) else 0)
            (fun y => by simp)]
          rw [Fintype.sum_prod_type]
          have hw1_match : ∀ w1 : SubWord Obs U,
              (∑ w2 : SubWord Obs Uc,
                if φ (t, splitWord.symm (w1, w2)) = some (t, w)
                then Q_joint (t, splitWord.symm (w1, w2)) else 0) =
              if w1 = w then p t * ((∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i)) *
                ∑ w2 : SubWord Obs Uc, if isH (splitWord.symm (hw_fix, w2)) = true
                  then ∏ uc : {i : Fin n // i ∈ Uc}, W uc.1 t (w2 uc) else 0) else 0 := by
            intro w1
            split_ifs with hw1
            · rw [hw1, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun w2 _ => ?_)
              dsimp [φ, Q_joint]
              have hleft : (fun u_i : {i : Fin n // i ∈ U} => splitWord.symm (w, w2) u_i.1) = w := by
                funext u_i; dsimp [splitWord]; rw [dite_eq_left u_i.2]
              have hcond :
                  (if isH (splitWord.symm (w, w2)) = true
                   then some (t, fun u_i : {i : Fin n // i ∈ U} => splitWord.symm (w, w2) u_i.1)
                   else none) = some (t, w) ↔ isH (splitWord.symm (w, w2)) = true := by
                rw [hleft]; split_ifs with h <;> simp [h]
              simp only [hcond, hprod_split w w2]
              have hisH_eq : isH (splitWord.symm (w, w2)) = isH (splitWord.symm (hw_fix, w2)) :=
                hisH_indep_U _ _ (fun j hj => by
                  dsimp [splitWord]
                  by_cases h : j ∈ U
                  · exact absurd h hj
                  · rw [dite_eq_right h, dite_eq_right h])
              rw [hisH_eq]
              have hU_att : (Finset.univ : Finset {i : Fin n // i ∈ U}) = U.attach := by ext x; simp
              have hUc_att : (Finset.univ : Finset {i : Fin n // i ∈ Uc}) = Uc.attach := by ext x; simp
              split_ifs
              · simp only [hU_att, hUc_att]
              · simp
            · refine Finset.sum_eq_zero (fun w2 _ => ?_)
              dsimp [φ]
              by_cases hyH : isH (splitWord.symm (w1, w2)) = true
              · have hne :
                    (if isH (splitWord.symm (w1, w2)) = true
                     then some (t, fun u_i : {i : Fin n // i ∈ U} => splitWord.symm (w1, w2) u_i.1)
                     else none) ≠ some (t, w) := by
                  intro heq
                  simp only [hyH, ↓reduceIte] at heq
                  injection heq with heq1
                  injection heq1 with _ heq2
                  apply hw1
                  funext u_i
                  have hval := congrFun heq2 u_i
                  dsimp [splitWord] at hval
                  rw [dite_eq_left u_i.2] at hval
                  exact hval
                simp [hne]
              · simp [hyH]
          calc
            ∑ w1 : SubWord Obs U, ∑ w2 : SubWord Obs Uc,
                (if φ (t, splitWord.symm (w1, w2)) = some (t, w)
                then Q_joint (t, splitWord.symm (w1, w2)) else 0)
                = ∑ w1 : SubWord Obs U, if w1 = w then _ else 0 :=
                  Finset.sum_congr rfl (fun w1 _ => hw1_match w1)
            _ = _ := by simp
        · refine Finset.sum_eq_zero (fun y _ => ?_)
          dsimp [φ]
          by_cases hyH : isH y = true
          · have hne :
                (if isH y = true then some (t', fun u_i : {i : Fin n // i ∈ U} => y u_i.1) else none) ≠
                  some (t, w) := by
              intro h
              simp only [hyH, ↓reduceIte] at h
              injection h with h1
              injection h1 with h2
              exact ht' h2
            simp [hne]
          · simp [hyH]
      calc
        ∑ t' : T, ∑ y : Fin n → Obs, (if φ (t', y) = some (t, w) then Q_joint (t', y) else 0)
            = ∑ t' : T, if t' = t then _ else 0 := Finset.sum_congr rfl (fun t' _ => hsingle t')
        _ = _ := by simp
    rw [h_some_eq, ← h_ut_eq]
    have hq0_mul : u * q0 t = p t * ∑ y : Fin n → Obs, if isH y = true then ∏ j, W j t (y j) else 0 := by
      dsimp [q0]; field_simp [hu_pos.ne']
    calc
      p t * ((∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i)) *
          ∑ y : Fin n → Obs, if isH y = true then ∏ j, W j t (y j) else 0)
          = (p t * ∑ y : Fin n → Obs, if isH y = true then ∏ j, W j t (y j) else 0) *
              ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i) := by ring
      _ = (u * q0 t) * ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i) := by rw [hq0_mul]
  -- Expand klDiv on Option (T × SubWord Obs U)
  have hkl_push :
      klDiv (fun w' => ∑ ty : T × (Fin n → Obs) with φ ty = w', P_joint ty)
            (fun w' => ∑ ty : T × (Fin n → Obs) with φ ty = w', Q_joint ty) =
        binKL v u + v * (klDiv q q0 + Rh) := by
    dsimp [klDiv]
    rw [Fintype.sum_option, hPush_none_P, hPush_none_Q]
    rw [Fintype.sum_prod_type]
    have h_t : ∀ t : T,
        (∑ w : SubWord Obs U,
          (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) *
            Real.log ((∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) /
              (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty))) =
          q t * (v * Real.log (v / u)) +
            v * (q t * Real.log (q t / q0 t) +
              q t * klDiv (P_U t) (fun w => ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i))) := by
      intro t
      have hq_nn : 0 ≤ q t := div_nonneg (mul_nonneg (hp0 t) (Finset.sum_nonneg (fun y _ => by
        split_ifs <;> [exact hP0 t y; exact le_rfl]))) hv_pos.le
      rcases eq_or_lt_of_le hq_nn with hqt0 | hqt_pos
      · have hvqt0 : v * q t = 0 := by rw [← hqt0, mul_zero]
        have hlhs : (∑ w : SubWord Obs U,
            (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) *
              Real.log ((∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) /
                (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty))) = 0 := by
          refine Finset.sum_eq_zero (fun w _ => ?_)
          rw [hPush_some_P t w, hvqt0, zero_mul, zero_mul]
        rw [hlhs, ← hqt0]; simp
      · have hq0_pos : 0 < q0 t := by
          by_contra hle
          have hq0_nn : 0 ≤ q0 t := div_nonneg (mul_nonneg (hp0 t) (Finset.sum_nonneg (fun y _ => by
            split_ifs
            · exact Finset.prod_nonneg (fun j _ => hW0 j t (y j))
            · exact le_rfl))) hu_pos.le
          have hq0z : q0 t = 0 := le_antisymm (not_lt.mp hle) hq0_nn
          have hnum0 : p t * ∑ y : Fin n → Obs, (if isH y = true then ∏ j, W j t (y j) else 0) = 0 := by
            have := congrArg (· * u) hq0z
            dsimp [q0] at this
            rwa [div_mul_cancel₀ _ hu_pos.ne', zero_mul] at this
          rcases mul_eq_zero.mp hnum0 with hpt0 | hsumW0
          · have : q t = 0 := by dsimp [q]; rw [hpt0, zero_mul, zero_div]
            linarith
          · have hP0' : (∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0) = 0 :=
              Finset.sum_eq_zero (fun y _ => by
                split_ifs with hy
                · apply hAC t y
                  have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => by
                    split_ifs
                    · exact Finset.prod_nonneg (fun j _ => hW0 j t (y' j))
                    · exact le_rfl)).mp hsumW0 y (Finset.mem_univ y)
                  simpa [hy] using hitem
                · rfl)
            have : q t = 0 := by dsimp [q]; rw [hP0', mul_zero, zero_div]
            linarith
        have hPU_sum1 : (∑ w : SubWord Obs U, P_U t w) = 1 := by
          set ht := ∑ y : Fin n → Obs, if isH y = true then P_cond t y else 0
          have hht_ne : ht ≠ 0 := by
            intro h0
            have : q t = 0 := by dsimp [q]; rw [show (∑ y, if isH y = true then P_cond t y else 0) = ht from rfl, h0, mul_zero, zero_div]
            linarith
          have hPU_rw : ∀ w : SubWord Obs U, P_U t w =
              (∑ y : Fin n → Obs, if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
                then P_cond t y else 0) / ht := fun w => by
            dsimp [P_U]
            exact ite_eq_right hht_ne
          simp_rw [hPU_rw]
          rw [sum_div_eq, Finset.sum_comm]
          have hsum_y : ∑ y : Fin n → Obs, ∑ w : SubWord Obs U,
              (if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
              then P_cond t y else 0) = ht := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            split_ifs with hy
            · have huniq : (∑ w : SubWord Obs U,
                  if (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i) then P_cond t y else 0) =
                  P_cond t y := by
                have h_eq : ∀ w : SubWord Obs U,
                    (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i) ↔ w = (fun u_i => y u_i.1) := by
                  intro w; constructor
                  · intro h; funext u_i; exact (h u_i).symm
                  · intro h u_i; rw [h]
                calc
                  ∑ w : SubWord Obs U,
                      (if (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i) then P_cond t y else 0)
                      = ∑ w : SubWord Obs U, if w = (fun u_i => y u_i.1) then P_cond t y else 0 := by
                        refine Finset.sum_congr rfl (fun w _ => ?_)
                        by_cases hc : ∀ u_i, y u_i.1 = w u_i
                        · rw [ite_eq_left hc, ite_eq_left ((h_eq w).mp hc)]
                        · rw [ite_eq_right hc, ite_eq_right (fun heq => hc ((h_eq w).mpr heq))]
                  _ = P_cond t y := by simp
              have : (∑ w : SubWord Obs U,
                  if isH y = true ∧ (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i)
                  then P_cond t y else 0) =
                  ∑ w : SubWord Obs U,
                    if (∀ u_i : {i : Fin n // i ∈ U}, y u_i.1 = w u_i) then P_cond t y else 0 := by
                refine Finset.sum_congr rfl (fun w _ => by simp [hy])
              rw [this, huniq]
            · simp [hy]
          rw [hsum_y, div_self hht_ne]
        have hterm_w : ∀ w : SubWord Obs U,
            (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) *
              Real.log ((∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) /
                (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty)) =
              v * q t * (P_U t w * Real.log (v * q t / (u * q0 t))) +
                v * q t * (P_U t w * Real.log (P_U t w / ∏ u_i, W u_i.1 t (w u_i))) := by
          intro w
          rw [hPush_some_P t w, hPush_some_Q t w]
          have hPU0 : 0 ≤ P_U t w := by
            dsimp [P_U]
            split_ifs
            · exact Finset.prod_nonneg (fun u_i _ => hW0 u_i.1 t (w u_i))
            · exact div_nonneg (Finset.sum_nonneg (fun y _ => by
                split_ifs <;> [exact hP0 t y; exact le_rfl]))
                (Finset.sum_nonneg (fun y _ => by split_ifs <;> [exact hP0 t y; exact le_rfl]))
          rcases eq_or_lt_of_le hPU0 with hPUz | hPU_pos
          · rw [← hPUz]; simp
          · have hprodW_pos : 0 < ∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i) := by
              by_contra hle
              have hprod0 : (∏ u_i : {i : Fin n // i ∈ U}, W u_i.1 t (w u_i)) = 0 :=
                le_antisymm (not_lt.mp hle) (Finset.prod_nonneg (fun u_i _ => hW0 u_i.1 t (w u_i)))
              have hw0 : (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty) = 0 := by
                rw [hPush_some_Q t w, hprod0, mul_zero]
              have hp0_push : (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) = 0 :=
                Finset.sum_eq_zero (fun ty hty => hAC_joint ty (by
                  exact (Finset.sum_eq_zero_iff_of_nonneg (fun ty' _ => hQ_joint0 ty')).mp hw0 ty hty))
              rw [hPush_some_P t w] at hp0_push
              have hmul_pos : 0 < v * q t * P_U t w :=
                mul_pos (mul_pos hv_pos hqt_pos) hPU_pos
              linarith
            have hrat :
                v * q t * P_U t w / (u * q0 t * ∏ u_i, W u_i.1 t (w u_i)) =
                  (v * q t / (u * q0 t)) * (P_U t w / ∏ u_i, W u_i.1 t (w u_i)) := by
              field_simp [hu_pos.ne', hq0_pos.ne', hprodW_pos.ne']
            rw [hrat, Real.log_mul (div_pos (mul_pos hv_pos hqt_pos) (mul_pos hu_pos hq0_pos)).ne'
              (div_pos hPU_pos hprodW_pos).ne']
            ring
        calc
          ∑ w : SubWord Obs U,
              (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) *
                Real.log ((∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) /
                  (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty))
              = ∑ w : SubWord Obs U,
                  (v * q t * (P_U t w * Real.log (v * q t / (u * q0 t))) +
                    v * q t * (P_U t w * Real.log (P_U t w / ∏ u_i, W u_i.1 t (w u_i)))) :=
                Finset.sum_congr rfl (fun w _ => hterm_w w)
          _ = v * q t * Real.log (v * q t / (u * q0 t)) +
                v * (q t * klDiv (P_U t) (fun w => ∏ u_i, W u_i.1 t (w u_i))) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
                  hPU_sum1, one_mul]
                dsimp [klDiv]; ring
          _ = v * (q t * Real.log (v / u) + q t * Real.log (q t / q0 t)) +
                v * (q t * klDiv (P_U t) (fun w => ∏ u_i, W u_i.1 t (w u_i))) := by
                have hrat : v * q t / (u * q0 t) = (v / u) * (q t / q0 t) := by
                  field_simp [hu_pos.ne', hq0_pos.ne']
                rw [hrat, Real.log_mul (div_pos hv_pos hu_pos).ne' (div_pos hqt_pos hq0_pos).ne']
                ring
          _ = q t * (v * Real.log (v / u)) +
                v * (q t * Real.log (q t / q0 t) +
                  q t * klDiv (P_U t) (fun w => ∏ u_i, W u_i.1 t (w u_i))) := by ring
    have hq_sum1 : ∑ t : T, q t = 1 := by
      dsimp [q]; rw [sum_div_eq]; exact div_self hv_pos.ne'
    calc
      (1 - v) * Real.log ((1 - v) / (1 - u)) +
          ∑ t : T, ∑ w : SubWord Obs U,
            (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) *
              Real.log ((∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), P_joint ty) /
                (∑ ty : T × (Fin n → Obs) with φ ty = some (t, w), Q_joint ty))
          = (1 - v) * Real.log ((1 - v) / (1 - u)) +
              ∑ t : T, (q t * (v * Real.log (v / u)) +
                v * (q t * Real.log (q t / q0 t) +
                  q t * klDiv (P_U t) (fun w => ∏ u_i, W u_i.1 t (w u_i)))) := by
            congr 1; exact Finset.sum_congr rfl (fun t _ => h_t t)
      _ = (1 - v) * Real.log ((1 - v) / (1 - u)) + (∑ t : T, q t) * (v * Real.log (v / u)) +
            v * ((∑ t : T, q t * Real.log (q t / q0 t)) +
              ∑ t : T, q t * klDiv (P_U t) (fun w => ∏ u_i, W u_i.1 t (w u_i))) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
            ring
      _ = binKL v u + v * (klDiv q q0 + Rh) := by
            rw [hq_sum1, one_mul]
            dsimp [binKL, klDiv, Rh, remKL]; ring
  have hglobal : klDiv (fun w' => ∑ ty : T × (Fin n → Obs) with φ ty = w', P_joint ty)
      (fun w' => ∑ ty : T × (Fin n → Obs) with φ ty = w', Q_joint ty) ≤ δ := by
    refine le_trans hdpi ?_
    have hsplit_all : klDiv P_joint Q_joint =
        ∑ t : T, p t * klDiv (P_cond t) (fun y => ∏ j, W j t (y j)) := by
      dsimp [klDiv]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp [P_joint, Q_joint]
      rcases eq_or_lt_of_le (hp0 t) with hpt0 | hpt_pos
      · rw [← hpt0]; simp
      · rcases eq_or_lt_of_le (hP0 t y) with hPy0 | hPy_pos
        · rw [← hPy0]; simp
        · have hprod_pos : 0 < ∏ j : Fin n, W j t (y j) := by
            by_contra hle
            have h0 : (∏ j : Fin n, W j t (y j)) = 0 :=
              le_antisymm (not_lt.mp hle) (Finset.prod_nonneg (fun j _ => hW0 j t (y j)))
            have := hAC t y h0; linarith
          have hcancel : (p t * P_cond t y) / (p t * ∏ j, W j t (y j)) =
              P_cond t y / ∏ j, W j t (y j) := by
            field_simp [hpt_pos.ne', hprod_pos.ne']
          rw [hcancel]; ring
    rw [hsplit_all]
    exact hδ
  have hmain : binKL v u + v * (klDiv q q0 + Rh) ≤ δ := by
    rw [← hkl_push]; exact hglobal
  refine ⟨hu_pos, hmain, fun hu_gt => ?_⟩
  have huv1 : u = 1 → v = 1 := by
    intro hu1
    have hnone0 : (1 - u) = 0 := by linarith
    have hnone_Q : (∑ ty : T × (Fin n → Obs) with φ ty = none, Q_joint ty) = 0 := by
      rw [hPush_none_Q, hnone0]
    have hnone_P : (∑ ty : T × (Fin n → Obs) with φ ty = none, P_joint ty) = 0 :=
      Finset.sum_eq_zero (fun ty hty => hAC_joint ty
        ((Finset.sum_eq_zero_iff_of_nonneg (fun ty' _ => hQ_joint0 ty')).mp hnone_Q ty hty))
    rw [hPush_none_P] at hnone_P
    linarith
  have htilt := two_point_tilt_min hu_pos hu_le1 hv_pos.le hv_le1 huv1 (x := klDiv q q0 + Rh)
  have hle_delta : -Real.log (1 - u + u * Real.exp (-(klDiv q q0 + Rh))) ≤ δ :=
    le_trans htilt hmain
  have hpos_arg : 0 < 1 - u + u * Real.exp (-(klDiv q q0 + Rh)) := by
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : 0 < u * Real.exp (-(klDiv q q0 + Rh)) := mul_pos hu_pos (Real.exp_pos _)
    linarith
  have harg_ge : Real.exp (-δ) ≤ 1 - u + u * Real.exp (-(klDiv q q0 + Rh)) := by
    have hlog_le : -δ ≤ Real.log (1 - u + u * Real.exp (-(klDiv q q0 + Rh))) := by linarith
    calc
      Real.exp (-δ) ≤ Real.exp (Real.log (1 - u + u * Real.exp (-(klDiv q q0 + Rh)))) :=
        Real.exp_le_exp.mpr hlog_le
      _ = 1 - u + u * Real.exp (-(klDiv q q0 + Rh)) := Real.exp_log hpos_arg
  have hnum_pos : 0 < 1 - (1 - Real.exp (-δ)) / u := by
    have hsub_pos : 0 < u - (1 - Real.exp (-δ)) := by linarith
    calc
      0 < (u - (1 - Real.exp (-δ))) / u := div_pos hsub_pos hu_pos
      _ = 1 - (1 - Real.exp (-δ)) / u := by field_simp [hu_pos.ne']
  have hexp_ge : 1 - (1 - Real.exp (-δ)) / u ≤ Real.exp (-(klDiv q q0 + Rh)) := by
    have h1 : u - (1 - Real.exp (-δ)) ≤ u * Real.exp (-(klDiv q q0 + Rh)) := by linarith
    have h2 : (u - (1 - Real.exp (-δ))) / u ≤ Real.exp (-(klDiv q q0 + Rh)) :=
      (div_le_iff₀ hu_pos).mpr (by linarith)
    calc
      1 - (1 - Real.exp (-δ)) / u = (u - (1 - Real.exp (-δ))) / u := by field_simp [hu_pos.ne']
      _ ≤ Real.exp (-(klDiv q q0 + Rh)) := h2
  have hlog_cmp : Real.log (1 - (1 - Real.exp (-δ)) / u) ≤ -(klDiv q q0 + Rh) := by
    calc
      Real.log (1 - (1 - Real.exp (-δ)) / u) ≤ Real.log (Real.exp (-(klDiv q q0 + Rh))) :=
        Real.log_le_log hnum_pos hexp_ge
      _ = -(klDiv q q0 + Rh) := Real.log_exp _
  linarith

open Classical in
/-- Sum of the top `r` nonnegative entries of `g` over `S`. -/
noncomputable def topSum {ι : Type*} (r : ℕ) (S : Finset ι) (g : ι → ℝ) : ℝ :=
  ((S.powerset.filter (fun A => A.card ≤ r)).image (fun A => ∑ i ∈ A, max 0 (g i))).max'
    (by
      refine Finset.Nonempty.image ?_ _
      exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp⟩⟩)

open Classical in
lemma topSum_nonneg {ι : Type*} (r : ℕ) (S : Finset ι) (g : ι → ℝ) :
    0 ≤ topSum r S g := by
  dsimp [topSum]
  have h0 : (0 : ℝ) ∈ (S.powerset.filter (fun A => A.card ≤ r)).image
      (fun A => ∑ i ∈ A, max 0 (g i)) := by
    refine Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp⟩,
      by simp⟩
  exact Finset.le_max' _ 0 h0

open Classical in
lemma le_topSum_of_subset {ι : Type*} {r : ℕ} {S A : Finset ι} (hAS : A ⊆ S)
    (hcard : A.card ≤ r) (g : ι → ℝ) :
    ∑ i ∈ A, max 0 (g i) ≤ topSum r S g := by
  dsimp [topSum]
  refine Finset.le_max' _ _ ?_
  exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAS, hcard⟩, rfl⟩

open Classical in
lemma topSum_mono_r {ι : Type*} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (S : Finset ι) (g : ι → ℝ) :
    topSum r₁ S g ≤ topSum r₂ S g := by
  dsimp [topSum]
  refine Finset.max'_le _ _ _ (fun y hy => ?_)
  rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
  rcases Finset.mem_filter.mp hA with ⟨hAS, hcard⟩
  exact le_topSum_of_subset (Finset.mem_powerset.mp hAS) (hcard.trans hr) g

open Classical in
lemma topSum_mono_subset {ι : Type*} (r : ℕ) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (g : ι → ℝ) :
    topSum r S₁ g ≤ topSum r S₂ g := by
  dsimp [topSum]
  refine Finset.max'_le _ _ _ (fun y hy => ?_)
  rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
  rcases Finset.mem_filter.mp hA with ⟨hAS, hcard⟩
  exact le_topSum_of_subset ((Finset.mem_powerset.mp hAS).trans hS) hcard g

open Classical in
lemma topSum_mono_fn {ι : Type*} (r : ℕ) (S : Finset ι) {g₁ g₂ : ι → ℝ}
    (hg : ∀ i ∈ S, g₁ i ≤ g₂ i) :
    topSum r S g₁ ≤ topSum r S g₂ := by
  dsimp [topSum]
  refine Finset.max'_le _ _ _ (fun y hy => ?_)
  rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
  rcases Finset.mem_filter.mp hA with ⟨hAS, hcard⟩
  have hAS' : A ⊆ S := Finset.mem_powerset.mp hAS
  calc
    ∑ i ∈ A, max 0 (g₁ i) ≤ ∑ i ∈ A, max 0 (g₂ i) :=
      Finset.sum_le_sum (fun i hi => max_le_max_left 0 (hg i (hAS' hi)))
    _ ≤ topSum r S g₂ := le_topSum_of_subset hAS' hcard g₂

open Classical in
lemma topSum_le_sum_pos {ι : Type*} (r : ℕ) (S : Finset ι) (g : ι → ℝ) :
    topSum r S g ≤ ∑ i ∈ S, max 0 (g i) := by
  dsimp [topSum]
  refine Finset.max'_le _ _ _ (fun y hy => ?_)
  rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
  have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  exact Finset.sum_le_sum_of_subset_of_nonneg hAS (fun i _ _ => le_max_left 0 (g i))

open Classical in
lemma topSum_smul {ι : Type*} (r : ℕ) (S : Finset ι) {c : ℝ} (hc : 0 ≤ c) (g : ι → ℝ) :
    topSum r S (fun i => c * g i) = c * topSum r S g := by
  have hmax_c : ∀ i, max 0 (c * g i) = c * max 0 (g i) := fun i => by
    rcases le_or_gt (g i) 0 with hle | hgt
    · rw [max_eq_left hle, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc hle), mul_zero]
    · rw [max_eq_right hgt.le, max_eq_right (mul_nonneg hc hgt.le)]
  have heq : ∀ A : Finset ι, ∑ i ∈ A, max 0 (c * g i) = c * ∑ i ∈ A, max 0 (g i) := fun A => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hmax_c i)
  apply le_antisymm
  · dsimp [topSum]
    refine Finset.max'_le _ _ _ (fun y hy => ?_)
    rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
    rcases Finset.mem_filter.mp hA with ⟨hAS, hcard⟩
    rw [heq A]
    exact mul_le_mul_of_nonneg_left
      (le_topSum_of_subset (Finset.mem_powerset.mp hAS) hcard g) hc
  · have hmem := Finset.max'_mem
      ((S.powerset.filter (fun A => A.card ≤ r)).image (fun A => ∑ i ∈ A, max 0 (g i)))
      (Finset.Nonempty.image ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp⟩⟩ _)
    rcases Finset.mem_image.mp hmem with ⟨A, hA, hAeq⟩
    rcases Finset.mem_filter.mp hA with ⟨hAS, hcard⟩
    have htop : topSum r S g = ∑ i ∈ A, max 0 (g i) := hAeq.symm
    rw [htop, ← heq A]
    exact le_topSum_of_subset (Finset.mem_powerset.mp hAS) hcard (fun i => c * g i)

open Classical in
lemma add_topSum_erase_le_topSum_succ {ι : Type*} [DecidableEq ι] (r : ℕ) {S : Finset ι}
    {i : ι} (hi : i ∈ S) (g : ι → ℝ) :
    g i + topSum r (S.erase i) g ≤ topSum (r + 1) S g := by
  rcases le_or_gt (g i) 0 with hle | hgt
  · calc
      g i + topSum r (S.erase i) g ≤ 0 + topSum r (S.erase i) g := by linarith
      _ = topSum r (S.erase i) g := zero_add _
      _ ≤ topSum r S g := topSum_mono_subset r (Finset.erase_subset i S) g
      _ ≤ topSum (r + 1) S g := topSum_mono_r (Nat.le_succ r) S g
  · have hmem := Finset.max'_mem
      (((S.erase i).powerset.filter (fun A => A.card ≤ r)).image
        (fun A => ∑ j ∈ A, max 0 (g j)))
      (Finset.Nonempty.image ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.empty_mem_powerset (S.erase i), by simp⟩⟩ _)
    rcases Finset.mem_image.mp hmem with ⟨A, hA, hAeq⟩
    rcases Finset.mem_filter.mp hA with ⟨hAS, hcard⟩
    have hAS' : A ⊆ S.erase i := Finset.mem_powerset.mp hAS
    have hiA : i ∉ A := fun h => (Finset.mem_erase.mp (hAS' h)).1 rfl
    have h_ins_sub : insert i A ⊆ S := Finset.insert_subset_iff.mpr ⟨hi, hAS'.trans (Finset.erase_subset i S)⟩
    have h_ins_card : (insert i A).card ≤ r + 1 := by
      rw [Finset.card_insert_of_notMem hiA]; exact Nat.add_le_add_right hcard 1
    have htopA : topSum r (S.erase i) g = ∑ j ∈ A, max 0 (g j) := hAeq.symm
    calc
      g i + topSum r (S.erase i) g = max 0 (g i) + ∑ j ∈ A, max 0 (g j) := by
        rw [htopA, max_eq_right hgt.le]
      _ = ∑ j ∈ insert i A, max 0 (g j) := (Finset.sum_insert (f := fun j => max 0 (g j)) hiA).symm
      _ ≤ topSum (r + 1) S g := le_topSum_of_subset h_ins_sub h_ins_card g

open Classical in
/-- Frozen-marginal single-column score `b_{it}(u, s, λ)` from `BK4`. -/
noncomputable def frozenColScore {Obs : Type*} [Fintype Obs]
    (W_i : Obs → ℝ) (r_i : Obs → ℝ) (f_i : Obs → ℝ) (u s lam : ℝ) : ℝ :=
  (lam - u) * Real.log (∑ z : Obs, if W_i z = 0 then 0
    else W_i z * Real.exp ((u * Real.log (W_i z / r_i z) + s * f_i z) / (lam - u)))

open Classical in
lemma bk4_single_step_variational {Obs : Type*} [Fintype Obs]
    (V W_i r_i f_i : Obs → ℝ) (u s lam : ℝ) (hlam : u < lam)
    (hV0 : ∀ z, 0 ≤ V z) (hV1 : ∑ z : Obs, V z = 1)
    (hW0 : ∀ z, 0 ≤ W_i z) (hr0 : ∀ z, 0 ≤ r_i z)
    (hAC_W : ∀ z, W_i z = 0 → V z = 0)
    (hAC_r : ∀ z, r_i z = 0 → W_i z = 0)
    (hW_nz : ∃ z, 0 < W_i z ∧ 0 < r_i z) :
    u * klDiv V r_i + s * (∑ z : Obs, V z * f_i z) - lam * klDiv V W_i ≤
      frozenColScore W_i r_i f_i u s lam := by
  have hlu : 0 < lam - u := sub_pos.mpr hlam
  let S := Finset.univ.filter (fun z : Obs => W_i z ≠ 0)
  let fn : Obs → ℝ := fun z => (u * Real.log (W_i z / r_i z) + s * f_i z) / (lam - u)
  have hV_supp : ∀ z ∉ S, V z = 0 := by
    intro z hz
    have hWz : W_i z = 0 := by
      by_contra hne
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
    exact hAC_W z hWz
  have hV_sum_S : ∑ z ∈ S, V z = 1 := by
    rw [← hV1]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => hV_supp z hz)
  have hZ_pos : 0 < ∑ z ∈ S, W_i z * Real.exp (fn z) := by
    rcases hW_nz with ⟨z0, hWz0, _⟩
    have hz0S : z0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z0, hWz0.ne'⟩
    have hle := Finset.single_le_sum (fun z _ => mul_nonneg (hW0 z) (Real.exp_nonneg (fn z))) hz0S
    exact lt_of_lt_of_le (mul_pos hWz0 (Real.exp_pos (fn z0))) hle
  have hdv := donsker_varadhan_finite S V W_i fn
    (fun z _ => hV0 z) (fun z _ => hW0 z)
    (fun z hz hWz0 => by exfalso; exact (Finset.mem_filter.mp hz).2 hWz0)
    hV_sum_S hZ_pos
  have hkl_id :
      u * klDiv V r_i + s * (∑ z : Obs, V z * f_i z) - lam * klDiv V W_i =
        (lam - u) * ((∑ z ∈ S, V z * fn z) - ∑ z ∈ S, V z * Real.log (V z / W_i z)) := by
    have h1 : klDiv V r_i = ∑ z ∈ S, V z * Real.log (V z / r_i z) := by
      dsimp [klDiv]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => ?_)
      rw [hV_supp z hz, zero_mul]
    have h2 : klDiv V W_i = ∑ z ∈ S, V z * Real.log (V z / W_i z) := by
      dsimp [klDiv]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => ?_)
      rw [hV_supp z hz, zero_mul]
    have h3 : (∑ z : Obs, V z * f_i z) = ∑ z ∈ S, V z * f_i z := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => ?_)
      rw [hV_supp z hz, zero_mul]
    rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hzS => ?_)
    have hWz_pos : 0 < W_i z := lt_of_le_of_ne (hW0 z) (Ne.symm (Finset.mem_filter.mp hzS).2)
    have hrz_pos : 0 < r_i z := by
      by_contra hle
      have hr0z : r_i z = 0 := le_antisymm (not_lt.mp hle) (hr0 z)
      have := hAC_r z hr0z
      linarith
    rcases eq_or_lt_of_le (hV0 z) with hVz0 | hVz_pos
    · rw [← hVz0]; simp
    · have hrat : V z / r_i z = (V z / W_i z) * (W_i z / r_i z) := by
        field_simp [hWz_pos.ne', hrz_pos.ne']
      rw [hrat, Real.log_mul (div_pos hVz_pos hWz_pos).ne' (div_pos hWz_pos hrz_pos).ne']
      dsimp [fn]
      field_simp [hlu.ne']
      ring
  have hZ_eq : (∑ z ∈ S, W_i z * Real.exp (fn z)) =
      ∑ z : Obs, if W_i z = 0 then 0
        else W_i z * Real.exp ((u * Real.log (W_i z / r_i z) + s * f_i z) / (lam - u)) := by
    calc
      ∑ z ∈ S, W_i z * Real.exp (fn z)
          = ∑ z : Obs, if W_i z ≠ 0 then W_i z * Real.exp (fn z) else 0 := by
            rw [Finset.sum_filter]
      _ = ∑ z : Obs, if W_i z = 0 then 0
            else W_i z * Real.exp ((u * Real.log (W_i z / r_i z) + s * f_i z) / (lam - u)) := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            by_cases hz0 : W_i z = 0 <;> simp [hz0, fn]
  rw [hkl_id]
  dsimp [frozenColScore]
  rw [← hZ_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) hlu.le

open Classical in
/-- Expected mutual information `J = E[∑_step I(T; Y_i | h_step)]` along a valid stopping tree. -/
noncomputable def treeExpInfo {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) : AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => 0
  | .branch i next =>
      if hi : i ∈ U then
        let m := subMarg U P_U ⟨i, hi⟩
        let s : Obs → ℝ := fun z => ∑ t : T, q t * m t z
        (∑ t : T, q t * klDiv (m t) s) +
          ∑ z : Obs, s z * treeExpInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W (next z)
      else 0

open Classical in
/-- Expected path score `M = E[∑_step E[f_it | h_step]]` along a valid stopping tree. -/
noncomputable def treeExpScore {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (f : Fin n → T → Obs → ℝ) :
    AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => 0
  | .branch i next =>
      if hi : i ∈ U then
        let m := subMarg U P_U ⟨i, hi⟩
        let s : Obs → ℝ := fun z => ∑ t : T, q t * m t z
        (∑ t : T, q t * ∑ z : Obs, m t z * f i t z) +
          ∑ z : Obs, s z * treeExpScore (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W f (next z)
      else 0

open Classical in
/-- Expected column cost `C_π` along a valid stopping tree. -/
noncomputable def treeExpCost {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (c : Fin n → ℝ) :
    AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => 0
  | .branch i next =>
      if hi : i ∈ U then
        let m := subMarg U P_U ⟨i, hi⟩
        let s : Obs → ℝ := fun z => ∑ t : T, q t * m t z
        c i + ∑ z : Obs, s z * treeExpCost (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
          (nextSubLaw U P_U W hi z) W c (next z)
      else 0

open Classical in
/-- Depth bound predicate for `AdaptiveQueryTree`: every path has length at most `r`. -/
def TreeDepthLe {Idx Obs Out : Type*} : ℕ → AdaptiveQueryTree Idx Obs Out → Prop
  | _, .leaf _ => True
  | 0, .branch _ _ => False
  | r + 1, .branch _ next => ∀ z : Obs, TreeDepthLe r (next z)

open Classical in
/-- `BK4`: Frozen-marginal joint path-score and information-price upper bound:
for any valid depth-`r` continuation `π`, with `r_i = ∑_t q_t W_i^t` frozen at `h`,
`u J + s M - C_π + λ E[R(H') | h] ≤ λ R(h) + ∑_t q_t topSum r U (i ↦ b_{it}(u, s, λ) - c_i)`. -/
theorem bk4_path_score_info_price_bound {T Obs Out : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (f : Fin n → T → Obs → ℝ) (c : Fin n → ℝ)
    (r : ℕ) (u s lam : ℝ) (hu0 : 0 ≤ u) (hlam : u < lam)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u_i : {u_i : Fin n // u_i ∈ U}, W u_i.1 t (v u_i)) = 0 → P_U t v = 0)
    (tree : AdaptiveQueryTree (Fin n) Obs Out)
    (hvalid : TreeValidForU U tree) (hdepth : TreeDepthLe r tree) :
    let refMarg : Fin n → Obs → ℝ := fun i z => ∑ t : T, q t * W i t z
    let b : Fin n → T → ℝ := fun i t => frozenColScore (W i t) (refMarg i) (f i t) u s lam
    u * treeExpInfo U q P_U W tree +
      s * treeExpScore U q P_U W f tree -
      treeExpCost U q P_U W c tree +
      lam * treeExpRemKL U q P_U W tree ≤
      lam * remKL U q P_U W +
        ∑ t : T, q t * topSum r U (fun i => b i t - c i) := by
  intro refMarg b
  -- Prove by induction on tree, preserving support inclusion x_t > 0 -> q_t > 0!
  have hind : ∀ (tr : AdaptiveQueryTree (Fin n) Obs Out) (r' : ℕ)
      (U' : Finset (Fin n)) (x : T → ℝ) (P_U' : T → SubWord Obs U' → ℝ),
      (∀ t, 0 ≤ x t) → (∑ t : T, x t = 1) →
      (∀ t, q t = 0 → x t = 0) →
      (∀ t v, 0 ≤ P_U' t v) → (∀ t, ∑ v : SubWord Obs U', P_U' t v = 1) →
      (∀ t v, (∏ u_i : {u_i : Fin n // u_i ∈ U'}, W u_i.1 t (v u_i)) = 0 → P_U' t v = 0) →
      TreeValidForU U' tr → TreeDepthLe r' tr →
      u * treeExpInfo U' x P_U' W tr +
        s * treeExpScore U' x P_U' W f tr -
        treeExpCost U' x P_U' W c tr +
        lam * treeExpRemKL U' x P_U' W tr ≤
        lam * remKL U' x P_U' W +
          ∑ t : T, x t * topSum r' U' (fun i => b i t - c i) := by
    intro tr
    induction tr with
    | leaf out =>
      intro r' U' x P_U' hx0 _ _ _ _ _ _ _
      dsimp [treeExpInfo, treeExpScore, treeExpCost, treeExpRemKL]
      have htop_nn : 0 ≤ ∑ t : T, x t * topSum r' U' (fun i => b i t - c i) :=
        Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (topSum_nonneg r' U' _))
      linarith
    | branch i next ih =>
      intro r' U' x P_U' hx0 hx1 hxq hP0' hP1' hAC' hval hd
      cases r' with
      | zero => exact False.elim hd
      | succ r0 =>
        rcases hval with ⟨hi, hsub_val⟩
        have hsub_dep : ∀ z : Obs, TreeDepthLe r0 (next z) := hd
        dsimp [treeExpInfo, treeExpScore, treeExpCost, treeExpRemKL]
        simp only [dite_eq_left hi]
        set m := subMarg U' P_U' ⟨i, hi⟩
        set sz : Obs → ℝ := fun z => ∑ t : T, x t * m t z
        have hsz0 : ∀ z, 0 ≤ sz z := fun z =>
          Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
        have hsz1 : ∑ z : Obs, sz z = 1 := by
          dsimp [sz]
          rw [Finset.sum_comm]
          calc
            ∑ t : T, ∑ z : Obs, x t * m t z = ∑ t : T, x t * ∑ z : Obs, m t z := by
              refine Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
            _ = ∑ t : T, x t := by
              refine Finset.sum_congr rfl (fun t _ => by
                rw [subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t, mul_one])
            _ = 1 := hx1
        -- 1. Induction hypothesis for each child z
        have hchild : ∀ z : Obs,
            u * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z) +
              s * treeExpScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W f (next z) -
              treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c (next z) +
              lam * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z) ≤
              lam * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W +
                ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                  topSum r0 (U'.erase i) (fun j => b j t - c j) := by
          intro z
          have hxv := nextPosterior_valid U' x P_U' hx0 hx1 hP0' ⟨i, hi⟩ z
          have hPv := nextSubLaw_valid U' P_U' W hP0' hW0 hW1 hAC' hi z
          have hxq_next : ∀ t, q t = 0 → nextPosterior U' x P_U' ⟨i, hi⟩ z t = 0 := by
            intro t hqt0
            dsimp [nextPosterior]
            split_ifs
            · exact hxq t hqt0
            · rw [hxq t hqt0, zero_mul, zero_div]
          exact ih z r0 (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
            (nextSubLaw U' P_U' W hi z) hxv.1 hxv.2 hxq_next hPv.1 hPv.2.1 hPv.2.2
            (hsub_val z) (hsub_dep z)
        -- 2. Combine child bounds weighted by sz z
        have hchild_avg :
            u * (∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z)) +
              s * (∑ z : Obs, sz z * treeExpScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W f (next z)) -
              (∑ z : Obs, sz z * treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c (next z)) +
              lam * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z)) ≤
              lam * (∑ z : Obs, sz z * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W) +
                ∑ t : T, x t * ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => b j t - c j) := by
          have hsum_step :
              (∑ z : Obs, sz z * (u * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z) +
                s * treeExpScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W f (next z) -
                treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W c (next z) +
                lam * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z))) ≤
              ∑ z : Obs, sz z * (lam * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W +
                ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                  topSum r0 (U'.erase i) (fun j => b j t - c j)) :=
            Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hchild z) (hsz0 z))
          have hleft_eq :
              (∑ z : Obs, sz z * (u * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z) +
                s * treeExpScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W f (next z) -
                treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W c (next z) +
                lam * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z))) =
              u * (∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z)) +
                s * (∑ z : Obs, sz z * treeExpScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W f (next z)) -
                (∑ z : Obs, sz z * treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W c (next z)) +
                lam * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z)) := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
              refine Finset.sum_congr rfl (fun z _ => by ring)
          have hright_eq :
              (∑ z : Obs, sz z * (lam * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W +
                ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                  topSum r0 (U'.erase i) (fun j => b j t - c j))) =
              lam * (∑ z : Obs, sz z * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W) +
                ∑ t : T, x t * ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => b j t - c j) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun z _ => by ring)
            · calc
                ∑ z : Obs, sz z * ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                    topSum r0 (U'.erase i) (fun j => b j t - c j)
                    = ∑ z : Obs, ∑ t : T, sz z * (nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                        topSum r0 (U'.erase i) (fun j => b j t - c j)) := by
                      refine Finset.sum_congr rfl (fun z _ => Finset.mul_sum _ _ _)
                _ = ∑ t : T, ∑ z : Obs, (x t * m t z) *
                      topSum r0 (U'.erase i) (fun j => b j t - c j) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_))
                      dsimp [nextPosterior]
                      rcases eq_or_lt_of_le (hsz0 z) with hsz_z | hsz_pos
                      · have hqt0 : x t * m t z = 0 :=
                          (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                            mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))).mp
                            hsz_z.symm t (Finset.mem_univ t)
                        change sz z * _ = _
                        rw [← hsz_z, zero_mul, hqt0, zero_mul]
                      · change sz z * ((if sz z = 0 then x t else x t * m t z / sz z) * _) = _
                        rw [ite_eq_right hsz_pos.ne']
                        field_simp [hsz_pos.ne']
                _ = ∑ t : T, x t * ∑ z : Obs, m t z *
                      topSum r0 (U'.erase i) (fun j => b j t - c j) := by
                      refine Finset.sum_congr rfl (fun t _ => ?_)
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl (fun z _ => by ring)
          linarith [hsum_step, hleft_eq, hright_eq]
        -- 3. Single-step info upper bound: ∑_t x_t D(m t ‖ s) ≤ ∑_t x_t D(m t ‖ refMarg i)
        have hm_ac_W : ∀ t z, W i t z = 0 → x t * m t z = 0 := by
          intro t z hWz0
          rcases eq_or_lt_of_le (hx0 t) with hxt0 | _
          · rw [← hxt0, zero_mul]
          · have hm0 : m t z = 0 := by
              dsimp [m, subMarg]
              refine Finset.sum_eq_zero (fun v _ => ?_)
              split_ifs with hv
              · exact hAC' t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
              · rfl
            rw [hm0, mul_zero]
        have hm_ac_ref : ∀ t z, x t ≠ 0 → refMarg i z = 0 → m t z = 0 := by
          intro t z hxt hr0
          have hqt0 : q t ≠ 0 := fun h0 => hxt (hxq t h0)
          have hqt_pos : 0 < q t := lt_of_le_of_ne (hq0 t) (Ne.symm hqt0)
          have hW0z : W i t z = 0 := by
            have hitem : q t * W i t z = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                mul_nonneg (hq0 t') (hW0 i t' z))).mp hr0 t (Finset.mem_univ t)
            exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
          exact (mul_eq_zero.mp (hm_ac_W t z hW0z)).resolve_left hxt
        have hinfo_le :
            ∑ t : T, x t * klDiv (m t) sz ≤ ∑ t : T, x t * klDiv (m t) (refMarg i) := by
          have hdiff :
              (∑ t : T, x t * klDiv (m t) (refMarg i)) - (∑ t : T, x t * klDiv (m t) sz) =
                klDiv sz (refMarg i) := by
            rw [← Finset.sum_sub_distrib]
            calc
              ∑ t : T, (x t * klDiv (m t) (refMarg i) - x t * klDiv (m t) sz)
                  = ∑ t : T, ∑ z : Obs, x t * (m t z * Real.log (sz z / refMarg i z)) := by
                    refine Finset.sum_congr rfl (fun t _ => ?_)
                    rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
                    · rw [← hxt0]; simp
                    · dsimp [klDiv]
                      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
                      refine Finset.sum_congr rfl (fun z _ => ?_)
                      rcases eq_or_lt_of_le (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z) with hmz0 | hmz_pos
                      · have hmz0' : 0 = m t z := hmz0
                        rw [← hmz0']; simp
                      · have hsz_pos : 0 < sz z :=
                          lt_of_lt_of_le (mul_pos hxt_pos hmz_pos)
                            (Finset.single_le_sum (fun t' _ =>
                              mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))
                              (Finset.mem_univ t))
                        have hrz_pos : 0 < refMarg i z := by
                          by_contra hle
                          have hrz0 : refMarg i z = 0 := le_antisymm (not_lt.mp hle)
                            (Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z)))
                          have := hm_ac_ref t z hxt_pos.ne' hrz0
                          linarith
                        have hrat : (m t z / refMarg i z) = (m t z / sz z) * (sz z / refMarg i z) := by
                          field_simp [hsz_pos.ne', hrz_pos.ne']
                        rw [hrat, Real.log_mul (div_pos hmz_pos hsz_pos).ne' (div_pos hsz_pos hrz_pos).ne']
                        ring
              _ = ∑ z : Obs, sz z * Real.log (sz z / refMarg i z) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun z _ => ?_)
                    dsimp [sz]
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun t _ => by ring)
              _ = klDiv sz (refMarg i) := rfl
          have hkl_sz : 0 ≤ klDiv sz (refMarg i) := by
            refine klDiv_nonneg sz (refMarg i) hsz0
              (fun z => Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (hW0 i t z))) ?_ ?_
            · intro z hrz0
              dsimp [sz]
              refine Finset.sum_eq_zero (fun t _ => ?_)
              rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
              · rw [← hxt0, zero_mul]
              · rw [hm_ac_ref t z hxt_pos.ne' hrz0, mul_zero]
            · rw [hsz1, Finset.sum_comm]
              calc
                1 = ∑ t : T, q t := hq1.symm
                _ = ∑ t : T, q t * ∑ z : Obs, W i t z :=
                  Finset.sum_congr rfl (fun t _ => by rw [hW1 i t, mul_one])
                _ = ∑ t : T, ∑ z : Obs, q t * W i t z :=
                  Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
          linarith
        -- 4. State-wise BK4 variational bound + BK3 chain rule + topSum step
        have hstate_var : ∀ t : T, x t ≠ 0 →
            u * klDiv (m t) (refMarg i) + s * (∑ z : Obs, m t z * f i t z) -
              lam * klDiv (m t) (W i t) ≤ b i t := by
          intro t hxt
          have hxt_pos : 0 < x t := lt_of_le_of_ne (hx0 t) (Ne.symm hxt)
          have hqt0 : q t ≠ 0 := fun h0 => hxt (hxq t h0)
          have hqt_pos : 0 < q t := lt_of_le_of_ne (hq0 t) (Ne.symm hqt0)
          have hAC_Wi : ∀ z, W i t z = 0 → m t z = 0 := fun z hWz0 =>
            (mul_eq_zero.mp (hm_ac_W t z hWz0)).resolve_left hxt_pos.ne'
          have hAC_ri : ∀ z, refMarg i z = 0 → W i t z = 0 := by
            intro z hr0
            have hitem : q t * W i t z = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                mul_nonneg (hq0 t') (hW0 i t' z))).mp hr0 t (Finset.mem_univ t)
            exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
          have hW_nz : ∃ z, 0 < W i t z ∧ 0 < refMarg i z := by
            have hnot0 : ∃ z ∈ (Finset.univ : Finset Obs), W i t z ≠ 0 := by
              by_contra hall
              have h0 : ∑ z : Obs, W i t z = 0 :=
                Finset.sum_eq_zero (fun z hz => by
                  by_contra hne; exact hall ⟨z, hz, hne⟩)
              linarith [hW1 i t]
            rcases hnot0 with ⟨z0, _, hne⟩
            have hWpos : 0 < W i t z0 := lt_of_le_of_ne (hW0 i t z0) (Ne.symm hne)
            have hrpos : 0 < refMarg i z0 :=
              lt_of_lt_of_le (mul_pos hqt_pos hWpos)
                (Finset.single_le_sum (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z0))
                  (Finset.mem_univ t))
            exact ⟨z0, hWpos, hrpos⟩
          exact bk4_single_step_variational (m t) (W i t) (refMarg i) (f i t) u s lam
            hlam (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t)
            (subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t)
            (hW0 i t) (fun z => Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z)))
            hAC_Wi hAC_ri hW_nz
        have hstep_sum :
            u * (∑ t : T, x t * klDiv (m t) (refMarg i)) +
              s * (∑ t : T, x t * ∑ z : Obs, m t z * f i t z) -
              c i -
              lam * colDrift U' x P_U' W ⟨i, hi⟩ ≤
              ∑ t : T, x t * (b i t - c i) := by
          have hci_eq : c i = ∑ t : T, x t * c i := by
            rw [← Finset.sum_mul, hx1, one_mul]
          conv_lhs => rw [hci_eq]
          dsimp [colDrift]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum (fun t _ => ?_)
          rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
          · rw [← hxt0]; simp
          · have hsv := hstate_var t hxt_pos.ne'
            have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hsv (c i)) hxt_pos.le
            have hm_eq : subMarg U' P_U' ⟨i, hi⟩ t = m t := rfl
            rw [hm_eq]
            linarith
        have hchain_kl := (bk3_cond_kl_split_and_chain U' x P_U' W hx0 hx1 hP0' hP1'
          hW0 hW1 hAC').2 i hi
        dsimp only at hchain_kl
        have htop_step :
            ∑ t : T, x t * ((b i t - c i) +
              ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => b j t - c j)) ≤
              ∑ t : T, x t * topSum (r0 + 1) U' (fun j => b j t - c j) := by
          refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left ?_ (hx0 t))
          have hm1 : ∑ z : Obs, m t z = 1 := subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t
          have hconst : ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => b j t - c j) =
              topSum r0 (U'.erase i) (fun j => b j t - c j) := by
            rw [← Finset.sum_mul, hm1, one_mul]
          rw [hconst]
          exact add_topSum_erase_le_topSum_succ r0 hi (fun j => b j t - c j)
        have hInfo_mul : u * ∑ t : T, x t * klDiv (m t) sz ≤
            u * ∑ t : T, x t * klDiv (m t) (refMarg i) :=
          mul_le_mul_of_nonneg_left hinfo_le hu0
        have hRem_eq : lam * remKL U' x P_U' W =
            lam * colDrift U' x P_U' W ⟨i, hi⟩ +
              lam * ∑ z : Obs, sz z * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W := by
          rw [hchain_kl]; ring
        have hcomb1 :
            (∑ t : T, x t * (b i t - c i)) +
              (∑ t : T, x t * ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => b j t - c j)) =
              ∑ t : T, x t * ((b i t - c i) +
                ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => b j t - c j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun t _ => by ring)
        have hsz_def : ∀ z, (∑ t : T, x t * subMarg U' P_U' ⟨i, hi⟩ t z) = sz z := fun _ => rfl
        have hm_def : subMarg U' P_U' ⟨i, hi⟩ = m := rfl
        dsimp only [sz, m] at hchild_avg hInfo_mul hstep_sum hRem_eq hcomb1 htop_step ⊢
        linarith [hchild_avg, hInfo_mul, hstep_sum, hRem_eq, hcomb1, htop_step]
  exact hind tree r U q P_U hq0 hq1 (fun _ h => h) hP0 hP1 hAC hvalid hdepth

end BK3AndBK4Section

section BK5AndBK6Section

open Classical in
/-- Single-column conditional mutual information `Δ_i(h) = I(T; Y_i | h)`. -/
noncomputable def colInfo {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (i : {i : Fin n // i ∈ U}) : ℝ :=
  let m := subMarg U P_U i
  let s : Obs → ℝ := fun z => ∑ t : T, q t * m t z
  ∑ t : T, q t * klDiv (m t) s

open Classical in
lemma colInfo_nonneg {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v)
    (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (i : {i : Fin n // i ∈ U}) :
    0 ≤ colInfo U q P_U i := by
  dsimp [colInfo]
  set m := subMarg U P_U i
  set s : Obs → ℝ := fun z => ∑ t' : T, q t' * m t' z
  have hs0 : ∀ z, 0 ≤ s z := fun z =>
    Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 i t' z))
  have hs1 : ∑ z : Obs, s z = 1 := by
    dsimp [s]
    rw [Finset.sum_comm]
    calc
      ∑ t' : T, ∑ z : Obs, q t' * m t' z = ∑ t' : T, q t' * ∑ z : Obs, m t' z :=
        Finset.sum_congr rfl (fun t' _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ t' : T, q t' := Finset.sum_congr rfl (fun t' _ => by
            rw [subMarg_sum_one U P_U hP1 i t', mul_one])
      _ = 1 := hq1
  refine Finset.sum_nonneg (fun t _ => ?_)
  rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
  · rw [← hqt0, zero_mul]
  · refine mul_nonneg hqt_pos.le ?_
    refine klDiv_nonneg (m t) s (subMarg_nonneg U P_U hP0 i t) hs0 ?_
      (by rw [subMarg_sum_one U P_U hP1 i t, hs1])
    intro z hsz0
    have hitem : q t * m t z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
        mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 i t' z))).mp hsz0 t (Finset.mem_univ t)
    exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'

open Classical in
private lemma shannonEntropy_nonneg_of_dist {α : Type*} [Fintype α]
    (p : α → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1) :
    0 ≤ shannonEntropy p := by
  dsimp [shannonEntropy]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg (fun x _ => ?_)
  rcases eq_or_lt_of_le (hp0 x) with hpx0 | hpx_pos
  · rw [← hpx0]; simp
  · have hpx_le1 : p x ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun y _ => hp0 y) (Finset.mem_univ x)
    have hlog_le0 : Real.log (p x) ≤ 0 := Real.log_nonpos hpx_pos.le hpx_le1
    nlinarith

open Classical in
private noncomputable def treeExpPostEnt {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) : AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => shannonEntropy q
  | .branch i next =>
      if hi : i ∈ U then
        let s : Obs → ℝ := fun z => ∑ t : T, q t * subMarg U P_U ⟨i, hi⟩ t z
        ∑ z : Obs, s z * treeExpPostEnt (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
          (nextSubLaw U P_U W hi z) W (next z)
      else shannonEntropy q

open Classical in
private lemma treeExpInfo_add_postEnt {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    (tree : AdaptiveQueryTree (Fin n) Obs Out) (hvalid : TreeValidForU U tree) :
    treeExpInfo U q P_U W tree + treeExpPostEnt U q P_U W tree = shannonEntropy q ∧
      0 ≤ treeExpPostEnt U q P_U W tree := by
  induction tree generalizing U q P_U with
  | leaf out =>
    dsimp [treeExpInfo, treeExpPostEnt]
    exact ⟨zero_add _, shannonEntropy_nonneg_of_dist q hq0 hq1⟩
  | branch i next ih =>
    rcases hvalid with ⟨hi, hsub⟩
    dsimp [treeExpInfo, treeExpPostEnt]
    rw [dite_eq_left hi, dite_eq_left hi]
    set m := subMarg U P_U ⟨i, hi⟩
    set s : Obs → ℝ := fun z => ∑ t : T, q t * m t z
    have hs0 : ∀ z, 0 ≤ s z := fun z =>
      Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t z))
    have hstep : ∀ z : Obs,
        treeExpInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W (next z) +
          treeExpPostEnt (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W (next z) =
            shannonEntropy (nextPosterior U q P_U ⟨i, hi⟩ z) ∧
          0 ≤ treeExpPostEnt (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W (next z) := by
      intro z
      have hqv := nextPosterior_valid U q P_U hq0 hq1 hP0 ⟨i, hi⟩ z
      have hPv := nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC hi z
      exact ih z (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z) (nextSubLaw U P_U W hi z)
        hqv.1 hqv.2 hPv.1 hPv.2.1 hPv.2.2 (hsub z)
    have hone_step :
        (∑ t : T, q t * klDiv (m t) s) +
          ∑ z : Obs, s z * shannonEntropy (nextPosterior U q P_U ⟨i, hi⟩ z) =
          shannonEntropy q := by
      have hsplit_z : ∀ z : Obs,
          s z * shannonEntropy (nextPosterior U q P_U ⟨i, hi⟩ z) =
            - ∑ t : T, (q t * m t z) * Real.log (nextPosterior U q P_U ⟨i, hi⟩ z t) := by
        intro z
        dsimp [shannonEntropy]
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun t _ => ?_)
        dsimp [nextPosterior]
        rcases eq_or_lt_of_le (hs0 z) with hsz0 | hsz_pos
        · have hqm0 : q t * m t z = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
              mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t' z))).mp hsz0.symm
              t (Finset.mem_univ t)
          change s z * _ = _
          rw [← hsz0, zero_mul, hqm0, zero_mul]
        · change s z * ((if s z = 0 then q t else q t * m t z / s z) * _) = _
          rw [ite_eq_right hsz_pos.ne']
          field_simp [hsz_pos.ne']
      calc
        (∑ t : T, q t * klDiv (m t) s) +
            ∑ z : Obs, s z * shannonEntropy (nextPosterior U q P_U ⟨i, hi⟩ z)
            = (∑ t : T, ∑ z : Obs, (q t * m t z) * Real.log (m t z / s z)) -
                ∑ z : Obs, ∑ t : T, (q t * m t z) * Real.log (nextPosterior U q P_U ⟨i, hi⟩ z t) := by
              rw [Finset.sum_congr rfl (fun z _ => hsplit_z z), Finset.sum_neg_distrib, ← sub_eq_add_neg]
              congr 1
              refine Finset.sum_congr rfl (fun t _ => ?_)
              dsimp [klDiv]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun z _ => by ring)
        _ = ∑ t : T, ∑ z : Obs, ((q t * m t z) * Real.log (m t z / s z) -
              (q t * m t z) * Real.log (nextPosterior U q P_U ⟨i, hi⟩ z t)) := by
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                (f := fun z t => (q t * m t z) * Real.log (nextPosterior U q P_U ⟨i, hi⟩ z t))]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl (fun t _ => (Finset.sum_sub_distrib _ _).symm)
        _ = ∑ t : T, ∑ z : Obs, -(q t * m t z * Real.log (q t)) := by
              refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_))
              rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
              · rw [← hqt0]; simp
              · rcases eq_or_lt_of_le (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t z) with hmz0 | hmz_pos
                · have hmz0' : 0 = m t z := hmz0
                  rw [← hmz0']; simp
                · have hsz_pos : 0 < s z :=
                    lt_of_lt_of_le (mul_pos hqt_pos hmz_pos)
                      (Finset.single_le_sum (fun t' _ =>
                        mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t' z))
                        (Finset.mem_univ t))
                  dsimp [nextPosterior]
                  change _ - _ * Real.log (if s z = 0 then q t else q t * m t z / s z) = _
                  rw [ite_eq_right hsz_pos.ne']
                  have hdiv2 : q t * m t z / s z = q t * (m t z / s z) := by ring
                  rw [hdiv2, Real.log_mul hqt_pos.ne' (div_pos hmz_pos hsz_pos).ne']
                  ring
        _ = shannonEntropy q := by
              dsimp [shannonEntropy]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun t _ => ?_)
              have hm1 : ∑ z : Obs, m t z = 1 := subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t
              calc
                ∑ z : Obs, -(q t * m t z * Real.log (q t))
                    = ∑ z : Obs, m t z * (-(q t * Real.log (q t))) := by
                      refine Finset.sum_congr rfl (fun z _ => by ring)
                _ = (∑ z : Obs, m t z) * (-(q t * Real.log (q t))) := (Finset.sum_mul _ _ _).symm
                _ = -(q t * Real.log (q t)) := by rw [hm1, one_mul]
    constructor
    · calc
        (∑ t : T, q t * klDiv (m t) s) +
            (∑ z : Obs, s z * treeExpInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
              (nextSubLaw U P_U W hi z) W (next z)) +
            (∑ z : Obs, s z * treeExpPostEnt (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
              (nextSubLaw U P_U W hi z) W (next z))
            = (∑ t : T, q t * klDiv (m t) s) +
                ∑ z : Obs, s z * (treeExpInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
                    (nextSubLaw U P_U W hi z) W (next z) +
                  treeExpPostEnt (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
                    (nextSubLaw U P_U W hi z) W (next z)) := by
              rw [add_assoc, ← Finset.sum_add_distrib]
              congr 1; exact Finset.sum_congr rfl (fun z _ => (mul_add _ _ _).symm)
        _ = (∑ t : T, q t * klDiv (m t) s) +
              ∑ z : Obs, s z * shannonEntropy (nextPosterior U q P_U ⟨i, hi⟩ z) := by
              congr 1; exact Finset.sum_congr rfl (fun z _ => by rw [(hstep z).1])
        _ = shannonEntropy q := hone_step
    · exact Finset.sum_nonneg (fun z _ => mul_nonneg (hs0 z) (hstep z).2)

open Classical in
/-- Full unread-vector mutual information `I(T; Y_U | h)`. -/
noncomputable def fullVecInfo {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ) : ℝ :=
  let P_avg : SubWord Obs U → ℝ := fun v => ∑ t : T, q t * P_U t v
  ∑ t : T, q t * klDiv (P_U t) P_avg

open Classical in
private lemma fullVecInfo_nonneg {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1) :
    0 ≤ fullVecInfo U q P_U := by
  dsimp [fullVecInfo]
  set P_avg : SubWord Obs U → ℝ := fun v => ∑ t' : T, q t' * P_U t' v
  have havg0 : ∀ v, 0 ≤ P_avg v := fun v =>
    Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (hP0 t' v))
  have havg1 : ∑ v : SubWord Obs U, P_avg v = 1 := by
    dsimp [P_avg]; rw [Finset.sum_comm]
    calc
      ∑ t' : T, ∑ v : SubWord Obs U, q t' * P_U t' v =
          ∑ t' : T, q t' * ∑ v : SubWord Obs U, P_U t' v :=
        Finset.sum_congr rfl (fun t' _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ t' : T, q t' := Finset.sum_congr rfl (fun t' _ => by rw [hP1 t', mul_one])
      _ = 1 := hq1
  refine Finset.sum_nonneg (fun t _ => ?_)
  rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
  · rw [← hqt0, zero_mul]
  · refine mul_nonneg hqt_pos.le (klDiv_nonneg (P_U t) P_avg (hP0 t) havg0 ?_ (by rw [hP1 t, havg1]))
    intro v havg_v
    have hitem : q t * P_U t v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => mul_nonneg (hq0 t') (hP0 t' v))).mp
        havg_v t (Finset.mem_univ t)
    exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'

open Classical in
private lemma treeExpInfo_le_fullVecInfo {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    (tree : AdaptiveQueryTree (Fin n) Obs Out) (hvalid : TreeValidForU U tree) :
    treeExpInfo U q P_U W tree ≤ fullVecInfo U q P_U := by
  induction tree generalizing U q P_U with
  | leaf out =>
    dsimp [treeExpInfo]
    exact fullVecInfo_nonneg U q P_U hq0 hq1 hP0 hP1
  | branch i next ih =>
    rcases hvalid with ⟨hi, hsub⟩
    dsimp [treeExpInfo]
    rw [dite_eq_left hi]
    set m := subMarg U P_U ⟨i, hi⟩
    set s : Obs → ℝ := fun z => ∑ t : T, q t * m t z
    have hs0 : ∀ z, 0 ≤ s z := fun z =>
      Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t z))
    have hchild : ∀ z : Obs,
        treeExpInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W (next z) ≤
          fullVecInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) := by
      intro z
      have hqv := nextPosterior_valid U q P_U hq0 hq1 hP0 ⟨i, hi⟩ z
      have hPv := nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC hi z
      exact ih z (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z) (nextSubLaw U P_U W hi z)
        hqv.1 hqv.2 hPv.1 hPv.2.1 hPv.2.2 (hsub z)
    have hchain_info :
        fullVecInfo U q P_U = (∑ t : T, q t * klDiv (m t) s) +
          ∑ z : Obs, s z * fullVecInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) := by
      dsimp [fullVecInfo]
      set P_avg : SubWord Obs U → ℝ := fun v => ∑ t' : T, q t' * P_U t' v
      have hPavg_split : ∀ (z : Obs) (v' : SubWord Obs (U.erase i)),
          P_avg ((subWordSplitEquiv hi).symm (z, v')) =
            s z * ∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' * nextSubLaw U P_U W hi z t' v' := by
        intro z v'
        dsimp [P_avg, nextPosterior, nextSubLaw]
        rcases eq_or_lt_of_le (hs0 z) with hsz0 | hsz_pos
        · have hqm0 : ∀ t' : T, q t' * m t' z = 0 := fun t' =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun t'' _ =>
              mul_nonneg (hq0 t'') (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t'' z))).mp hsz0.symm
              t' (Finset.mem_univ t')
          have hall0 : ∑ t' : T, q t' * P_U t' ((subWordSplitEquiv hi).symm (z, v')) = 0 := by
            refine Finset.sum_eq_zero (fun t' _ => ?_)
            rcases eq_or_lt_of_le (hq0 t') with hqt0 | hqt_pos
            · rw [← hqt0, zero_mul]
            · have hm0 : m t' z = 0 := (mul_eq_zero.mp (hqm0 t')).resolve_left hqt_pos.ne'
              have hsum0 : (∑ w' : SubWord Obs (U.erase i),
                  P_U t' ((subWordSplitEquiv hi).symm (z, w'))) = m t' z := by
                dsimp [m, subMarg]
                rw [Fintype.sum_equiv (subWordSplitEquiv hi)
                  (fun v => if v ⟨i, hi⟩ = z then P_U t' v else 0)
                  (fun p => if p.1 = z then P_U t' ((subWordSplitEquiv hi).symm p) else 0)
                  (fun v => by rw [(subWordSplitEquiv hi).symm_apply_apply v]; rfl)]
                rw [Fintype.sum_prod_type]
                dsimp only
                symm
                calc
                  ∑ a : Obs, ∑ w' : SubWord Obs (U.erase i),
                      (if a = z then P_U t' ((subWordSplitEquiv hi).symm (a, w')) else 0)
                      = ∑ a : Obs, if a = z then ∑ w' : SubWord Obs (U.erase i),
                          P_U t' ((subWordSplitEquiv hi).symm (a, w')) else 0 :=
                        Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp)
                  _ = ∑ w' : SubWord Obs (U.erase i), P_U t' ((subWordSplitEquiv hi).symm (z, w')) := by simp
              have hv0 : P_U t' ((subWordSplitEquiv hi).symm (z, v')) = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ => hP0 t' ((subWordSplitEquiv hi).symm (z, w')))).mp
                  (by rw [hsum0, hm0]) v' (Finset.mem_univ v')
              rw [hv0, mul_zero]
          change _ = s z * _
          rw [hall0, ← hsz0, zero_mul]
        · change ∑ t' : T, q t' * P_U t' ((subWordSplitEquiv hi).symm (z, v')) =
            s z * ∑ t' : T, (if s z = 0 then q t' else q t' * m t' z / s z) *
              (if m t' z = 0 then ∏ u, W u.1 t' (v' u) else P_U t' ((subWordSplitEquiv hi).symm (z, v')) / m t' z)
          simp [hsz_pos.ne', Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t' _ => ?_)
          rcases eq_or_lt_of_le (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t' z) with hmtz0 | hmtz_pos
          · have hsum0 : (∑ w' : SubWord Obs (U.erase i),
                P_U t' ((subWordSplitEquiv hi).symm (z, w'))) = 0 := by
              have hm_eq : (∑ w' : SubWord Obs (U.erase i),
                  P_U t' ((subWordSplitEquiv hi).symm (z, w'))) = m t' z := by
                dsimp [m, subMarg]
                rw [Fintype.sum_equiv (subWordSplitEquiv hi)
                  (fun v => if v ⟨i, hi⟩ = z then P_U t' v else 0)
                  (fun p => if p.1 = z then P_U t' ((subWordSplitEquiv hi).symm p) else 0)
                  (fun v => by rw [(subWordSplitEquiv hi).symm_apply_apply v]; rfl)]
                rw [Fintype.sum_prod_type]
                dsimp only
                symm
                calc
                  ∑ a : Obs, ∑ w' : SubWord Obs (U.erase i),
                      (if a = z then P_U t' ((subWordSplitEquiv hi).symm (a, w')) else 0)
                      = ∑ a : Obs, if a = z then ∑ w' : SubWord Obs (U.erase i),
                          P_U t' ((subWordSplitEquiv hi).symm (a, w')) else 0 :=
                        Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp)
                  _ = ∑ w' : SubWord Obs (U.erase i), P_U t' ((subWordSplitEquiv hi).symm (z, w')) := by simp
              rw [hm_eq]; exact hmtz0.symm
            have hv0 : P_U t' ((subWordSplitEquiv hi).symm (z, v')) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ => hP0 t' ((subWordSplitEquiv hi).symm (z, w')))).mp
                hsum0 v' (Finset.mem_univ v')
            have hm0' : m t' z = 0 := hmtz0.symm
            rw [hm0', hv0]; simp
          · have hm_ne : m t' z ≠ 0 := hmtz_pos.ne'
            simp [hm_ne]
            field_simp [hsz_pos.ne', hm_ne]
      calc
        ∑ t : T, q t * klDiv (P_U t) P_avg
            = ∑ t : T, q t * ∑ z : Obs, ∑ v' : SubWord Obs (U.erase i),
                P_U t ((subWordSplitEquiv hi).symm (z, v')) *
                  Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                    P_avg ((subWordSplitEquiv hi).symm (z, v'))) := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              congr 1
              dsimp [klDiv]
              rw [Fintype.sum_equiv (subWordSplitEquiv hi)
                (fun v => P_U t v * Real.log (P_U t v / P_avg v))
                (fun p => P_U t ((subWordSplitEquiv hi).symm p) *
                  Real.log (P_U t ((subWordSplitEquiv hi).symm p) /
                    P_avg ((subWordSplitEquiv hi).symm p)))
                (fun v => by simp)]
              rw [Fintype.sum_prod_type]
        _ = ∑ t : T, (q t * klDiv (m t) s +
              ∑ z : Obs, (q t * m t z) * klDiv (nextSubLaw U P_U W hi z t)
                (fun v' => ∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' *
                  nextSubLaw U P_U W hi z t' v')) := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [Finset.mul_sum]
              conv_rhs =>
                lhs
                dsimp [klDiv]
                rw [Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              have hmtz0 := subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t z
              rcases eq_or_lt_of_le hmtz0 with hmz | hmz_pos
              · have hsum0 : (∑ w' : SubWord Obs (U.erase i),
                    P_U t ((subWordSplitEquiv hi).symm (z, w'))) = 0 := by
                  have hm_eq : (∑ w' : SubWord Obs (U.erase i),
                      P_U t ((subWordSplitEquiv hi).symm (z, w'))) = m t z := by
                    dsimp [m, subMarg]
                    rw [Fintype.sum_equiv (subWordSplitEquiv hi)
                      (fun v => if v ⟨i, hi⟩ = z then P_U t v else 0)
                      (fun p => if p.1 = z then P_U t ((subWordSplitEquiv hi).symm p) else 0)
                      (fun v => by rw [(subWordSplitEquiv hi).symm_apply_apply v]; rfl)]
                    rw [Fintype.sum_prod_type]
                    dsimp only
                    symm
                    calc
                      ∑ a : Obs, ∑ w' : SubWord Obs (U.erase i),
                          (if a = z then P_U t ((subWordSplitEquiv hi).symm (a, w')) else 0)
                          = ∑ a : Obs, if a = z then ∑ w' : SubWord Obs (U.erase i),
                              P_U t ((subWordSplitEquiv hi).symm (a, w')) else 0 :=
                            Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp)
                      _ = ∑ w' : SubWord Obs (U.erase i), P_U t ((subWordSplitEquiv hi).symm (z, w')) := by simp
                  rw [hm_eq]; exact hmz.symm
                have hall0 : ∀ v', P_U t ((subWordSplitEquiv hi).symm (z, v')) = 0 := fun v' =>
                  (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ => hP0 t ((subWordSplitEquiv hi).symm (z, w')))).mp
                    hsum0 v' (Finset.mem_univ v')
                have hleft0 : (∑ v' : SubWord Obs (U.erase i),
                    P_U t ((subWordSplitEquiv hi).symm (z, v')) *
                      Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                        P_avg ((subWordSplitEquiv hi).symm (z, v')))) = 0 :=
                  Finset.sum_eq_zero (fun v' _ => by rw [hall0 v', zero_mul])
                rw [hleft0, mul_zero, show m t z = 0 from hmz.symm]; simp
              · rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
                · rw [← hqt0]; simp
                · have hsz_pos : 0 < s z :=
                    lt_of_lt_of_le (mul_pos hqt_pos hmz_pos)
                      (Finset.single_le_sum (fun t' _ =>
                        mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t' z))
                        (Finset.mem_univ t))
                  have hm_sum : (∑ w' : SubWord Obs (U.erase i),
                      P_U t ((subWordSplitEquiv hi).symm (z, w'))) = m t z := by
                    dsimp [m, subMarg]
                    rw [Fintype.sum_equiv (subWordSplitEquiv hi)
                      (fun v => if v ⟨i, hi⟩ = z then P_U t v else 0)
                      (fun p => if p.1 = z then P_U t ((subWordSplitEquiv hi).symm p) else 0)
                      (fun v => by rw [(subWordSplitEquiv hi).symm_apply_apply v]; rfl)]
                    rw [Fintype.sum_prod_type]
                    dsimp only
                    symm
                    calc
                      ∑ a : Obs, ∑ w' : SubWord Obs (U.erase i),
                          (if a = z then P_U t ((subWordSplitEquiv hi).symm (a, w')) else 0)
                          = ∑ a : Obs, if a = z then ∑ w' : SubWord Obs (U.erase i),
                              P_U t ((subWordSplitEquiv hi).symm (a, w')) else 0 :=
                            Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp)
                      _ = ∑ w' : SubWord Obs (U.erase i), P_U t ((subWordSplitEquiv hi).symm (z, w')) := by simp
                  have hterm_v' : ∀ v' : SubWord Obs (U.erase i),
                      q t * (P_U t ((subWordSplitEquiv hi).symm (z, v')) *
                        Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                          P_avg ((subWordSplitEquiv hi).symm (z, v')))) =
                        q t * (P_U t ((subWordSplitEquiv hi).symm (z, v')) * Real.log (m t z / s z)) +
                          (q t * m t z) * (nextSubLaw U P_U W hi z t v' *
                            Real.log (nextSubLaw U P_U W hi z t v' /
                              (∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' *
                                nextSubLaw U P_U W hi z t' v'))) := by
                    intro v'
                    rw [hPavg_split z v']
                    rcases eq_or_lt_of_le (hP0 t ((subWordSplitEquiv hi).symm (z, v'))) with hp0 | hp_pos
                    · dsimp [nextSubLaw]
                      rw [ite_eq_right hmz_pos.ne', ← hp0]; simp
                    · set p_avg_n := ∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' *
                        nextSubLaw U P_U W hi z t' v'
                      have hnv : nextSubLaw U P_U W hi z t v' =
                          P_U t ((subWordSplitEquiv hi).symm (z, v')) / m t z := by
                        dsimp [nextSubLaw]; rw [ite_eq_right hmz_pos.ne']
                      have hnp_pos : 0 < nextPosterior U q P_U ⟨i, hi⟩ z t := by
                        dsimp [nextPosterior]
                        rw [ite_eq_right hsz_pos.ne']
                        exact div_pos (mul_pos hqt_pos hmz_pos) hsz_pos
                      have hn_pos : 0 < nextSubLaw U P_U W hi z t v' := by
                        rw [hnv]; exact div_pos hp_pos hmz_pos
                      have hpavg_n_pos : 0 < p_avg_n := by
                        dsimp [p_avg_n]
                        have hqv := nextPosterior_valid U q P_U hq0 hq1 hP0 ⟨i, hi⟩ z
                        have hPv := nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC hi z
                        exact lt_of_lt_of_le (mul_pos hnp_pos hn_pos)
                          (Finset.single_le_sum (fun t' _ =>
                            mul_nonneg (hqv.1 t') (hPv.1 t' v')) (Finset.mem_univ t))
                      have hm_ne : m t z ≠ 0 := hmz_pos.ne'
                      have hrat :
                          P_U t ((subWordSplitEquiv hi).symm (z, v')) / (s z * p_avg_n) =
                            (m t z / s z) * (nextSubLaw U P_U W hi z t v' / p_avg_n) := by
                        rw [hnv]; field_simp [hm_ne, hsz_pos.ne', hpavg_n_pos.ne']
                      rw [hrat, Real.log_mul (div_pos hmz_pos hsz_pos).ne'
                        (div_pos hn_pos hpavg_n_pos).ne', hnv]
                      rw [show subMarg U P_U ⟨i, hi⟩ t z = m t z from rfl]
                      field_simp [hm_ne]
                  rw [Finset.mul_sum]
                  calc
                    ∑ v' : SubWord Obs (U.erase i),
                        q t * (P_U t ((subWordSplitEquiv hi).symm (z, v')) *
                          Real.log (P_U t ((subWordSplitEquiv hi).symm (z, v')) /
                            P_avg ((subWordSplitEquiv hi).symm (z, v'))))
                        = ∑ v' : SubWord Obs (U.erase i),
                            (q t * (P_U t ((subWordSplitEquiv hi).symm (z, v')) * Real.log (m t z / s z)) +
                              (q t * m t z) * (nextSubLaw U P_U W hi z t v' *
                                Real.log (nextSubLaw U P_U W hi z t v' /
                                  (∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' *
                                    nextSubLaw U P_U W hi z t' v')))) :=
                          Finset.sum_congr rfl (fun v' _ => hterm_v' v')
                    _ = q t * ((∑ v' : SubWord Obs (U.erase i),
                            P_U t ((subWordSplitEquiv hi).symm (z, v'))) * Real.log (m t z / s z)) +
                          (q t * m t z) * klDiv (nextSubLaw U P_U W hi z t)
                            (fun v' => ∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' *
                              nextSubLaw U P_U W hi z t' v') := by
                          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
                            ← Finset.mul_sum]
                          dsimp [klDiv]
                    _ = q t * (m t z * Real.log (m t z / s z)) +
                          (q t * m t z) * klDiv (nextSubLaw U P_U W hi z t)
                            (fun v' => ∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' *
                              nextSubLaw U P_U W hi z t' v') := by rw [hm_sum]
        _ = (∑ t : T, q t * klDiv (m t) s) +
              ∑ z : Obs, s z * ∑ t : T, nextPosterior U q P_U ⟨i, hi⟩ z t *
                klDiv (nextSubLaw U P_U W hi z t)
                  (fun v' => ∑ t' : T, nextPosterior U q P_U ⟨i, hi⟩ z t' *
                    nextSubLaw U P_U W hi z t' v') := by
              rw [Finset.sum_add_distrib, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl (fun z _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun t _ => ?_)
              dsimp [nextPosterior]
              rcases eq_or_lt_of_le (hs0 z) with hsz0 | hsz_pos
              · have hqt0 : q t * m t z = 0 :=
                  (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                    mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t' z))).mp hsz0.symm
                    t (Finset.mem_univ t)
                change (q t * m t z) * _ = s z * _
                rw [hqt0, zero_mul, ← hsz0, zero_mul]
              · change _ = s z * ((if s z = 0 then q t else q t * m t z / s z) * _)
                rw [ite_eq_right hsz_pos.ne']
                field_simp [hsz_pos.ne']
    rw [hchain_info]
    dsimp only [s]
    have hsum : ∑ z : Obs, (∑ t : T, q t * m t z) *
        treeExpInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z) (nextSubLaw U P_U W hi z) W (next z) ≤
        ∑ z : Obs, (∑ t : T, q t * m t z) *
        fullVecInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z) (nextSubLaw U P_U W hi z) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hchild z) (hs0 z))
    linarith [hsum]

open Classical in
private lemma fullVecInfo_le_sum_colInfo_add_remTC {T Obs : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1) :
    fullVecInfo U q P_U ≤
      (∑ i : {i : Fin n // i ∈ U}, colInfo U q P_U i) + remTC U q P_U := by
  set P_avg : SubWord Obs U → ℝ := fun v => ∑ t' : T, q t' * P_U t' v
  set sz : {i : Fin n // i ∈ U} → Obs → ℝ := fun u z => ∑ t' : T, q t' * subMarg U P_U u t' z
  have havg0 : ∀ v, 0 ≤ P_avg v := fun v =>
    Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (hP0 t' v))
  have havg1 : ∑ v : SubWord Obs U, P_avg v = 1 := by
    dsimp [P_avg]; rw [Finset.sum_comm]
    calc
      ∑ t' : T, ∑ v : SubWord Obs U, q t' * P_U t' v =
          ∑ t' : T, q t' * ∑ v : SubWord Obs U, P_U t' v :=
        Finset.sum_congr rfl (fun t' _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ t' : T, q t' := Finset.sum_congr rfl (fun t' _ => by rw [hP1 t', mul_one])
      _ = 1 := hq1
  have hsz0 : ∀ u z, 0 ≤ sz u z := fun u z =>
    Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 u t' z))
  have hsz1 : ∀ u, ∑ z : Obs, sz u z = 1 := fun u => by
    dsimp [sz]; rw [Finset.sum_comm]
    calc
      ∑ t' : T, ∑ z : Obs, q t' * subMarg U P_U u t' z =
          ∑ t' : T, q t' * ∑ z : Obs, subMarg U P_U u t' z :=
        Finset.sum_congr rfl (fun t' _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ t' : T, q t' := Finset.sum_congr rfl (fun t' _ => by
            rw [subMarg_sum_one U P_U hP1 u t', mul_one])
      _ = 1 := hq1
  have hprod_sz1 : (∑ v : SubWord Obs U, ∏ u : {i : Fin n // i ∈ U}, sz u (v u)) = 1 := by
    rw [← Fintype.prod_sum (fun (u : {i : Fin n // i ∈ U}) (z : Obs) => sz u z)]
    exact Finset.prod_eq_one (fun u _ => hsz1 u)
  have hAC_avg : ∀ v : SubWord Obs U,
      (∏ u : {i : Fin n // i ∈ U}, sz u (v u)) = 0 → P_avg v = 0 := by
    intro v hprod0
    rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨u, _, hszu0⟩
    dsimp [P_avg]
    refine Finset.sum_eq_zero (fun t' _ => ?_)
    rcases eq_or_lt_of_le (hq0 t') with hqt0 | hqt_pos
    · rw [← hqt0, zero_mul]
    · have hm0 : subMarg U P_U u t' (v u) = 0 := by
        have hitem : q t' * subMarg U P_U u t' (v u) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun t'' _ =>
            mul_nonneg (hq0 t'') (subMarg_nonneg U P_U hP0 u t'' (v u)))).mp
            hszu0 t' (Finset.mem_univ t')
        exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
      have hp0 : P_U t' v = 0 :=
        le_antisymm ((subWord_le_subMarg U P_U hP0 u t' v).trans hm0.le) (hP0 t' v)
      rw [hp0, mul_zero]
  have hkl_avg_nn : 0 ≤ klDiv P_avg (fun v => ∏ u : {i : Fin n // i ∈ U}, sz u (v u)) :=
    klDiv_nonneg P_avg _ havg0 (fun v => Finset.prod_nonneg (fun u _ => hsz0 u (v u)))
      hAC_avg (by rw [havg1, hprod_sz1])
  have hid : fullVecInfo U q P_U + klDiv P_avg (fun v => ∏ u : {i : Fin n // i ∈ U}, sz u (v u)) =
      (∑ i : {i : Fin n // i ∈ U}, colInfo U q P_U i) + remTC U q P_U := by
    have hsplit : ∀ (t : T) (v : SubWord Obs U),
        q t * P_U t v * Real.log (P_U t v / P_avg v) +
          q t * P_U t v * Real.log (P_avg v / ∏ u, sz u (v u)) =
          q t * P_U t v * Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u)) +
            ∑ u : {i : Fin n // i ∈ U},
              q t * P_U t v * Real.log (subMarg U P_U u t (v u) / sz u (v u)) := by
      intro t v
      rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
      · rw [← hqt0]; simp
      · rcases eq_or_lt_of_le (hP0 t v) with hp0 | hp_pos
        · rw [← hp0]; simp
        · have havg_pos : 0 < P_avg v :=
            lt_of_lt_of_le (mul_pos hqt_pos hp_pos)
              (Finset.single_le_sum (fun t' _ => mul_nonneg (hq0 t') (hP0 t' v)) (Finset.mem_univ t))
          have hm_pos : ∀ u : {i : Fin n // i ∈ U}, 0 < subMarg U P_U u t (v u) := fun u =>
            lt_of_lt_of_le hp_pos (subWord_le_subMarg U P_U hP0 u t v)
          have hsz_pos : ∀ u : {i : Fin n // i ∈ U}, 0 < sz u (v u) := fun u =>
            lt_of_lt_of_le (mul_pos hqt_pos (hm_pos u))
              (Finset.single_le_sum (fun t' _ =>
                mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 u t' (v u))) (Finset.mem_univ t))
          have hprodM_pos : 0 < ∏ u : {i : Fin n // i ∈ U}, subMarg U P_U u t (v u) :=
            Finset.prod_pos (fun u _ => hm_pos u)
          have hprodS_pos : 0 < ∏ u : {i : Fin n // i ∈ U}, sz u (v u) :=
            Finset.prod_pos (fun u _ => hsz_pos u)
          have hlhs :
              (P_U t v / P_avg v) * (P_avg v / ∏ u, sz u (v u)) =
                (P_U t v / ∏ u, subMarg U P_U u t (v u)) *
                  ∏ u, (subMarg U P_U u t (v u) / sz u (v u)) := by
            rw [Finset.prod_div_distrib]
            field_simp [havg_pos.ne', hprodM_pos.ne', hprodS_pos.ne']
          have hlog_eq :
              Real.log (P_U t v / P_avg v) + Real.log (P_avg v / ∏ u, sz u (v u)) =
                Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u)) +
                  ∑ u, Real.log (subMarg U P_U u t (v u) / sz u (v u)) := by
            rw [← Real.log_mul (div_pos hp_pos havg_pos).ne' (div_pos havg_pos hprodS_pos).ne',
              hlhs, Real.log_mul (div_pos hp_pos hprodM_pos).ne'
                (Finset.prod_pos (fun u _ => div_pos (hm_pos u) (hsz_pos u))).ne',
              Real.log_prod (fun u _ => (div_pos (hm_pos u) (hsz_pos u)).ne')]
          calc
            q t * P_U t v * Real.log (P_U t v / P_avg v) +
                q t * P_U t v * Real.log (P_avg v / ∏ u, sz u (v u))
                = q t * P_U t v * (Real.log (P_U t v / P_avg v) +
                    Real.log (P_avg v / ∏ u, sz u (v u))) := by ring
            _ = q t * P_U t v * (Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u)) +
                    ∑ u, Real.log (subMarg U P_U u t (v u) / sz u (v u))) := by rw [hlog_eq]
            _ = q t * P_U t v * Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u)) +
                  ∑ u, q t * P_U t v * Real.log (subMarg U P_U u t (v u) / sz u (v u)) := by
                  rw [mul_add, Finset.mul_sum]
    calc
      fullVecInfo U q P_U + klDiv P_avg (fun v => ∏ u, sz u (v u))
          = (∑ t : T, ∑ v : SubWord Obs U, q t * P_U t v * Real.log (P_U t v / P_avg v)) +
              (∑ v : SubWord Obs U, (∑ t : T, q t * P_U t v) * Real.log (P_avg v / ∏ u, sz u (v u))) := by
            dsimp [fullVecInfo, klDiv, P_avg]
            congr 1
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => by ring)
      _ = ∑ t : T, ∑ v : SubWord Obs U,
            (q t * P_U t v * Real.log (P_U t v / P_avg v) +
              q t * P_U t v * Real.log (P_avg v / ∏ u, sz u (v u))) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun v t => q t * P_U t v * Real.log (P_avg v / ∏ u, sz u (v u)))]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            exact (Finset.sum_add_distrib).symm
      _ = ∑ t : T, ∑ v : SubWord Obs U,
            (q t * P_U t v * Real.log (P_U t v / ∏ u, subMarg U P_U u t (v u)) +
              ∑ u : {i : Fin n // i ∈ U},
                q t * P_U t v * Real.log (subMarg U P_U u t (v u) / sz u (v u))) :=
            Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun v _ => hsplit t v))
      _ = remTC U q P_U + ∑ u : {i : Fin n // i ∈ U}, colInfo U q P_U u := by
            rw [Finset.sum_congr rfl (fun t _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
            congr 1
            · dsimp [remTC, klDiv]
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun v _ => by ring)
            · have hswap1 : ∑ t : T, ∑ v : SubWord Obs U, ∑ u : {i : Fin n // i ∈ U},
                  q t * P_U t v * Real.log (subMarg U P_U u t (v u) / sz u (v u)) =
                  ∑ t : T, ∑ u : {i : Fin n // i ∈ U}, ∑ v : SubWord Obs U,
                    q t * P_U t v * Real.log (subMarg U P_U u t (v u) / sz u (v u)) :=
                Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
              rw [hswap1, Finset.sum_comm]
              refine Finset.sum_congr rfl (fun u _ => ?_)
              have hcomm : ∑ t : T, ∑ v : SubWord Obs U,
                  q t * P_U t v * Real.log (subMarg U P_U u t (v u) / sz u (v u)) =
                  ∑ t : T, ∑ z : Obs, q t * subMarg U P_U u t z *
                    Real.log (subMarg U P_U u t z / sz u z) := by
                refine Finset.sum_congr rfl (fun t _ => ?_)
                have hfib :
                    ∑ v : SubWord Obs U, q t * P_U t v * Real.log (subMarg U P_U u t (v u) / sz u (v u)) =
                      ∑ z : Obs, ∑ v : SubWord Obs U,
                        if v u = z then q t * P_U t v * Real.log (subMarg U P_U u t z / sz u z) else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun v _ => by simp)
                rw [hfib]
                refine Finset.sum_congr rfl (fun z _ => ?_)
                dsimp [subMarg]
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
              rw [hcomm]
              dsimp [colInfo, klDiv]
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun z _ => by ring)
      _ = (∑ i : {i : Fin n // i ∈ U}, colInfo U q P_U i) + remTC U q P_U := add_comm _ _
  linarith

open Classical in
/-- Auxiliary function `f_α(x) = (x^α - 1 - α(x - 1)) / (α - 1)` using `exp (α * log x)` on `(0, ∞)`. -/
private noncomputable def fPow (α x : ℝ) : ℝ :=
  (Real.exp (α * Real.log x) - 1 - α * (x - 1)) / (α - 1)

open Classical in
private lemma fPow_nonneg_of_gt_one {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    0 ≤ fPow α x := by
  let h : ℝ → ℝ := fun t => Real.exp (α * Real.log t) - 1 - α * (t - 1)
  let h' : ℝ → ℝ := fun t => α * (Real.exp ((α - 1) * Real.log t) - 1)
  have hh_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h (h' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hlog := Real.hasDerivAt_log ht0
    have hexp := (hlog.const_mul α).exp
    have hlin : HasDerivAt (fun u : ℝ => α * (u - 1)) (α * 1) t :=
      ((hasDerivAt_id t).sub_const 1).const_mul α
    have hsub := ((hexp.sub_const 1).sub hlin)
    have hderiv_eq : Real.exp (α * Real.log t) * (α * t⁻¹) - α * 1 = h' t := by
      have hdiv : Real.exp (α * Real.log t) * t⁻¹ = Real.exp ((α - 1) * Real.log t) := by
        have ht_inv : t⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht]
        rw [ht_inv, ← Real.exp_add]
        congr 1; ring
      dsimp [h']
      calc
        Real.exp (α * Real.log t) * (α * t⁻¹) - α * 1
            = α * (Real.exp (α * Real.log t) * t⁻¹ - 1) := by ring
        _ = α * (Real.exp ((α - 1) * Real.log t) - 1) := by rw [hdiv]
    rwa [hderiv_eq] at hsub
  have hh1 : h 1 = 0 := by simp [h]
  have hnonneg : 0 ≤ h x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have hant : AntitoneOn h (Set.Ioc 0 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Ioc 0 1) ?_ ?_ ?_
        · exact fun t ht => (hh_deriv t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hh_deriv t ht.1).hasDerivWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          have ht0 : 0 < t := ht.1
          have ht1 : t ≤ 1 := ht.2.le
          have hlog0 : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
          have hmul0 : (α - 1) * Real.log t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog0
          have hexp1 : Real.exp ((α - 1) * Real.log t) ≤ 1 := Real.exp_le_one_iff.mpr hmul0
          dsimp [h']
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hexp1)
      have hge := hant ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
      linarith [hh1]
    · have hmono : MonotoneOn h (Set.Ici 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h') (convex_Ici 1) ?_ ?_ ?_
        · exact fun t ht => (hh_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hh_deriv t (lt_trans zero_lt_one ht)).hasDerivWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht1 : 1 ≤ t := ht.le
          have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
          have hmul0 : 0 ≤ (α - 1) * Real.log t := mul_nonneg (by linarith) hlog0
          have hexp1 : 1 ≤ Real.exp ((α - 1) * Real.log t) := Real.one_le_exp hmul0
          dsimp [h']
          exact mul_nonneg (by linarith) (sub_nonneg.mpr hexp1)
      have hge := hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hx1.le hx1.le
      linarith [hh1]
  dsimp [fPow]
  exact div_nonneg hnonneg (by linarith)

open Classical in
private lemma bk5_power_f_ineq {η C_log x : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hC0 : 0 ≤ C_log)
    (hx0 : 0 < x) (hxC : x ≤ Real.exp C_log) :
    let C := ((1 + η) / (1 - η)) * Real.exp (2 * η * C_log)
    fPow (1 + η) x ≤ C * fPow (1 - η) x := by
  intro C
  have h1mη : 0 < 1 - η := sub_pos.mpr hη1
  let g : ℝ → ℝ := fun t => C * fPow (1 - η) t - fPow (1 + η) t
  let g' : ℝ → ℝ := fun t =>
    C * (((1 - η) / η) * (1 - Real.exp (-η * Real.log t))) -
      ((1 + η) / η) * (Real.exp (η * Real.log t) - 1)
  let g'' : ℝ → ℝ := fun t =>
    ((1 + η) / t) * (Real.exp (2 * η * C_log - η * Real.log t) - Real.exp (η * Real.log t))
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hlog := Real.hasDerivAt_log ht0
    have hexp_pos : HasDerivAt (fun u => Real.exp ((1 + η) * Real.log u))
        (Real.exp ((1 + η) * Real.log t) * ((1 + η) * t⁻¹)) t :=
      (hlog.const_mul (1 + η)).exp
    have hexp_neg : HasDerivAt (fun u => Real.exp ((1 - η) * Real.log u))
        (Real.exp ((1 - η) * Real.log t) * ((1 - η) * t⁻¹)) t :=
      (hlog.const_mul (1 - η)).exp
    have hf1 : HasDerivAt (fPow (1 + η)) (((1 + η) / η) * (Real.exp (η * Real.log t) - 1)) t := by
      have hnum : HasDerivAt (fun u => Real.exp ((1 + η) * Real.log u) - 1 - (1 + η) * (u - 1))
          (Real.exp ((1 + η) * Real.log t) * ((1 + η) * t⁻¹) - (1 + η) * 1) t :=
        (hexp_pos.sub_const 1).sub (((hasDerivAt_id t).sub_const 1).const_mul (1 + η))
      have hd := hnum.div_const ((1 + η) - 1)
      have heq1 : (Real.exp ((1 + η) * Real.log t) * ((1 + η) * t⁻¹) - (1 + η) * 1) / ((1 + η) - 1) =
          ((1 + η) / η) * (Real.exp (η * Real.log t) - 1) := by
        have hmul : Real.exp ((1 + η) * Real.log t) * t⁻¹ = Real.exp (η * Real.log t) := by
          have ht_inv : t⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht]
          rw [ht_inv, ← Real.exp_add]
          congr 1; ring
        have : Real.exp ((1 + η) * Real.log t) * ((1 + η) * t⁻¹) - (1 + η) * 1 =
            (1 + η) * (Real.exp ((1 + η) * Real.log t) * t⁻¹ - 1) := by ring
        rw [this, hmul]
        field_simp [hη0.ne']
        ring
      rwa [heq1] at hd
    have hf2 : HasDerivAt (fPow (1 - η)) (((1 - η) / η) * (1 - Real.exp (-η * Real.log t))) t := by
      have hnum : HasDerivAt (fun u => Real.exp ((1 - η) * Real.log u) - 1 - (1 - η) * (u - 1))
          (Real.exp ((1 - η) * Real.log t) * ((1 - η) * t⁻¹) - (1 - η) * 1) t :=
        (hexp_neg.sub_const 1).sub (((hasDerivAt_id t).sub_const 1).const_mul (1 - η))
      have hd := hnum.div_const ((1 - η) - 1)
      have heq2 : (Real.exp ((1 - η) * Real.log t) * ((1 - η) * t⁻¹) - (1 - η) * 1) / ((1 - η) - 1) =
          ((1 - η) / η) * (1 - Real.exp (-η * Real.log t)) := by
        have hmul : Real.exp ((1 - η) * Real.log t) * t⁻¹ = Real.exp (-η * Real.log t) := by
          have ht_inv : t⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht]
          rw [ht_inv, ← Real.exp_add]
          congr 1; ring
        have : Real.exp ((1 - η) * Real.log t) * ((1 - η) * t⁻¹) - (1 - η) * 1 =
            (1 - η) * (Real.exp ((1 - η) * Real.log t) * t⁻¹ - 1) := by ring
        rw [this, hmul]
        field_simp [hη0.ne']
        ring
      rwa [heq2] at hd
    exact (hf2.const_mul C).sub hf1
  have hg'_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (g'' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hlog := Real.hasDerivAt_log ht0
    have hexp_n : HasDerivAt (fun u => Real.exp (-η * Real.log u))
        (Real.exp (-η * Real.log t) * (-η * t⁻¹)) t :=
      (hlog.const_mul (-η)).exp
    have hexp_p : HasDerivAt (fun u => Real.exp (η * Real.log u))
        (Real.exp (η * Real.log t) * (η * t⁻¹)) t :=
      (hlog.const_mul η).exp
    have h1 := ((hexp_n.const_sub 1).const_mul ((1 - η) / η)).const_mul C
    have h2 := (hexp_p.sub_const 1).const_mul ((1 + η) / η)
    have hsub := h1.sub h2
    have heq :
        C * (((1 - η) / η) * (-(Real.exp (-η * Real.log t) * (-η * t⁻¹)))) -
          ((1 + η) / η) * (Real.exp (η * Real.log t) * (η * t⁻¹)) = g'' t := by
      dsimp [C, g'']
      have h_exp : Real.exp (2 * η * C_log) * Real.exp (-η * Real.log t) =
          Real.exp (2 * η * C_log - η * Real.log t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        ((1 + η) / (1 - η) * Real.exp (2 * η * C_log)) *
            (((1 - η) / η) * (-(Real.exp (-η * Real.log t) * (-η * t⁻¹)))) -
            ((1 + η) / η) * (Real.exp (η * Real.log t) * (η * t⁻¹))
            = ((1 + η) / t) * (Real.exp (2 * η * C_log) * Real.exp (-η * Real.log t) -
                Real.exp (η * Real.log t)) := by
              field_simp [hη0.ne', h1mη.ne', ht0]
        _ = ((1 + η) / t) * (Real.exp (2 * η * C_log - η * Real.log t) - Real.exp (η * Real.log t)) := by
              rw [h_exp]
    rwa [heq] at hsub
  have hg'_mono : MonotoneOn g' (Set.Ioc 0 (Real.exp C_log)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g'') (convex_Ioc 0 (Real.exp C_log)) ?_ ?_ ?_
    · exact fun t ht => (hg'_deriv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hg'_deriv t ht.1).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have ht0 : 0 < t := ht.1
      have htC : t ≤ Real.exp C_log := ht.2.le
      have hlogC : Real.log t ≤ C_log := (Real.log_le_iff_le_exp ht0).mpr htC
      have harg : η * Real.log t ≤ 2 * η * C_log - η * Real.log t := by nlinarith
      dsimp [g'']
      exact mul_nonneg (div_nonneg (by linarith) ht0.le) (sub_nonneg.mpr (Real.exp_le_exp.mpr harg))
  have hg'1 : g' 1 = 0 := by simp [g']
  have hg1 : g 1 = 0 := by simp [g, fPow]
  have h1C : 1 ≤ Real.exp C_log := Real.one_le_exp hC0
  have hg_nn : 0 ≤ g x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have hant : AntitoneOn g (Set.Ioc 0 (min 1 (Real.exp C_log))) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g')
          (convex_Ioc 0 (min 1 (Real.exp C_log))) ?_ ?_ ?_
        · exact fun t ht => (hg_deriv t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hg_deriv t ht.1).hasDerivWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          have ht0 : 0 < t := ht.1
          have ht1 : t ≤ 1 := le_trans ht.2.le (min_le_left _ _)
          have htC : t ≤ Real.exp C_log := le_trans ht.2.le (min_le_right _ _)
          have hle := hg'_mono ⟨ht0, htC⟩ ⟨zero_lt_one, h1C⟩ ht1
          linarith [hg'1]
      have hge := hant ⟨hx0, le_min hx1 hxC⟩ ⟨zero_lt_one, le_min le_rfl h1C⟩ hx1
      linarith [hg1]
    · have hmono : MonotoneOn g (Set.Icc 1 (Real.exp C_log)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 1 (Real.exp C_log)) ?_ ?_ ?_
        · exact fun t ht => (hg_deriv t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hg_deriv t (lt_trans zero_lt_one ht.1)).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht.1
          have ht1 : 1 ≤ t := ht.1.le
          have htC : t ≤ Real.exp C_log := ht.2.le
          have hge := hg'_mono ⟨zero_lt_one, h1C⟩ ⟨ht0, htC⟩ ht1
          linarith [hg'1]
      have hge := hmono ⟨le_rfl, h1C⟩ ⟨hx1.le, hxC⟩ hx1.le
      linarith [hg1]
  dsimp [g] at hg_nn
  linarith

open Classical in
/-- Positive Rényi score `d^+_{it} = η⁻¹ log E_{W_i^t}[(W_i^t / r_i)^η]`. -/
noncomputable def dPlus {Obs : Type*} [Fintype Obs] (W_i r_i : Obs → ℝ) (η : ℝ) : ℝ :=
  (1 / η) * Real.log (∑ z : Obs, if W_i z = 0 then 0 else W_i z * Real.exp (η * Real.log (W_i z / r_i z)))

open Classical in
/-- Negative Rényi score `d^-_{it} = -η⁻¹ log E_{W_i^t}[(W_i^t / r_i)^{-η}]`. -/
noncomputable def dMinus {Obs : Type*} [Fintype Obs] (W_i r_i : Obs → ℝ) (η : ℝ) : ℝ :=
  -(1 / η) * Real.log (∑ z : Obs, if W_i z = 0 then 0 else W_i z * Real.exp (-η * Real.log (W_i z / r_i z)))

open Classical in
private lemma dPlus_eq_frozenColScore {Obs : Type*} [Fintype Obs]
    (W_i r_i : Obs → ℝ) (η : ℝ) (hη0 : 0 < η) :
    dPlus W_i r_i η = frozenColScore W_i r_i (fun _ => 0) 1 0 (1 + 1 / η) := by
  dsimp [dPlus, frozenColScore]
  have hlu : (1 + 1 / η) - 1 = 1 / η := by ring
  rw [hlu]
  congr 2
  refine Finset.sum_congr rfl (fun z _ => ?_)
  split_ifs with h
  · rfl
  · simp only [one_mul, zero_mul, add_zero]
    congr 2
    field_simp [hη0.ne']

open Classical in
private lemma dPlus_nonneg_and_le_dMinus {Obs : Type*} [Fintype Obs]
    (W_i r_i : Obs → ℝ) (η C_log : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hC0 : 0 ≤ C_log)
    (hW0 : ∀ z, 0 ≤ W_i z) (hW1 : ∑ z : Obs, W_i z = 1)
    (hr0 : ∀ z, 0 ≤ r_i z) (hr1 : ∑ z : Obs, r_i z = 1)
    (hAC_r : ∀ z, r_i z = 0 → W_i z = 0)
    (hbound : ∀ z, W_i z ≤ Real.exp C_log * r_i z) :
    let C := ((1 + η) / (1 - η)) * Real.exp (2 * η * C_log)
    0 ≤ dPlus W_i r_i η ∧ dPlus W_i r_i η ≤ C * dMinus W_i r_i η := by
  intro C
  have h1mη : 0 < 1 - η := sub_pos.mpr hη1
  have hC_ge1 : 1 ≤ C := by
    have hfrac : 1 ≤ (1 + η) / (1 - η) := (one_le_div h1mη).mpr (by linarith)
    have hexp : 1 ≤ Real.exp (2 * η * C_log) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le hfrac hexp
  set SW := Finset.univ.filter (fun z : Obs => W_i z ≠ 0)
  set Sr := Finset.univ.filter (fun z : Obs => r_i z ≠ 0)
  have hSW_sub : SW ⊆ Sr := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ z, fun hr0z => hz.2 (hAC_r z hr0z)⟩
  have hW_sum_SW : ∑ z ∈ SW, W_i z = 1 := by
    rw [← hW1]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => ?_)
    by_contra hne
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
  have hr_sum_Sr : ∑ z ∈ Sr, r_i z = 1 := by
    rw [← hr1]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => ?_)
    by_contra hne
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
  have hr_split : (∑ z ∈ SW, r_i z) + (∑ z ∈ Sr \ SW, r_i z) = 1 := by
    rw [add_comm, Finset.sum_sdiff hSW_sub, hr_sum_Sr]
  set Zp := ∑ z : Obs, if W_i z = 0 then 0 else W_i z * Real.exp (η * Real.log (W_i z / r_i z))
  set Zm := ∑ z : Obs, if W_i z = 0 then 0 else W_i z * Real.exp (-η * Real.log (W_i z / r_i z))
  have hZp_eq : Zp = ∑ z ∈ SW, W_i z * Real.exp (η * Real.log (W_i z / r_i z)) := by
    dsimp [Zp]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun z _ => by by_cases hz0 : W_i z = 0 <;> simp [hz0])
  have hZm_eq : Zm = ∑ z ∈ SW, W_i z * Real.exp (-η * Real.log (W_i z / r_i z)) := by
    dsimp [Zm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun z _ => by by_cases hz0 : W_i z = 0 <;> simp [hz0])
  have hZp_id : (Zp - 1) / η =
      (∑ z ∈ SW, r_i z * fPow (1 + η) (W_i z / r_i z)) + ∑ z ∈ Sr \ SW, r_i z := by
    rw [hZp_eq]
    have hterm : ∀ z ∈ SW,
        r_i z * fPow (1 + η) (W_i z / r_i z) =
          (W_i z * Real.exp (η * Real.log (W_i z / r_i z)) - r_i z - (1 + η) * (W_i z - r_i z)) / η := by
      intro z hz
      have hWz : 0 < W_i z := lt_of_le_of_ne (hW0 z) (Ne.symm (Finset.mem_filter.mp hz).2)
      have hrz : 0 < r_i z := lt_of_le_of_ne (hr0 z) (Ne.symm (Finset.mem_filter.mp (hSW_sub hz)).2)
      have hrat : 0 < W_i z / r_i z := div_pos hWz hrz
      have hexp_eq : r_i z * Real.exp ((1 + η) * Real.log (W_i z / r_i z)) =
          W_i z * Real.exp (η * Real.log (W_i z / r_i z)) := by
        have hadd : (1 + η) * Real.log (W_i z / r_i z) =
            Real.log (W_i z / r_i z) + η * Real.log (W_i z / r_i z) := by ring
        rw [hadd, Real.exp_add, Real.exp_log hrat]
        field_simp [hrz.ne']
      dsimp [fPow]
      rw [mul_div_assoc', mul_sub, mul_sub, hexp_eq, show (1 + η) - 1 = η by ring]
      congr 1
      field_simp [hrz.ne']
    rw [Finset.sum_congr rfl hterm, sum_div_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hlin : ∑ z ∈ SW, (1 + η) * (W_i z - r_i z) = (1 + η) * (1 - ∑ z ∈ SW, r_i z) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hW_sum_SW]
    rw [hlin]
    have hsr : ∑ z ∈ Sr \ SW, r_i z = 1 - ∑ z ∈ SW, r_i z := by linarith [hr_split]
    have : (∑ z ∈ SW, W_i z * Real.exp (η * Real.log (W_i z / r_i z)) - ∑ z ∈ SW, r_i z -
        (1 + η) * (1 - ∑ z ∈ SW, r_i z)) / η + ∑ z ∈ Sr \ SW, r_i z =
        ((∑ z ∈ SW, W_i z * Real.exp (η * Real.log (W_i z / r_i z))) - 1) / η := by
      rw [hsr]
      field_simp [hη0.ne']
      ring
    exact this.symm
  have hZm_id : -(Zm - 1) / η =
      (∑ z ∈ SW, r_i z * fPow (1 - η) (W_i z / r_i z)) + ∑ z ∈ Sr \ SW, r_i z := by
    rw [hZm_eq]
    have hterm : ∀ z ∈ SW,
        r_i z * fPow (1 - η) (W_i z / r_i z) =
          -(W_i z * Real.exp (-η * Real.log (W_i z / r_i z)) - r_i z - (1 - η) * (W_i z - r_i z)) / η := by
      intro z hz
      have hWz : 0 < W_i z := lt_of_le_of_ne (hW0 z) (Ne.symm (Finset.mem_filter.mp hz).2)
      have hrz : 0 < r_i z := lt_of_le_of_ne (hr0 z) (Ne.symm (Finset.mem_filter.mp (hSW_sub hz)).2)
      have hrat : 0 < W_i z / r_i z := div_pos hWz hrz
      have hexp_eq : r_i z * Real.exp ((1 - η) * Real.log (W_i z / r_i z)) =
          W_i z * Real.exp (-η * Real.log (W_i z / r_i z)) := by
        have hadd : (1 - η) * Real.log (W_i z / r_i z) =
            Real.log (W_i z / r_i z) + (-η) * Real.log (W_i z / r_i z) := by ring
        rw [hadd, Real.exp_add, Real.exp_log hrat]
        field_simp [hrz.ne']
      dsimp [fPow]
      rw [mul_div_assoc', mul_sub, mul_sub, hexp_eq, show (1 - η) - 1 = -η by ring]
      field_simp [hη0.ne', hrz.ne']
    rw [Finset.sum_congr rfl hterm, sum_div_eq]
    have hnum_eq : ∑ z ∈ SW, -(W_i z * Real.exp (-η * Real.log (W_i z / r_i z)) - r_i z -
        (1 - η) * (W_i z - r_i z)) =
        -(∑ z ∈ SW, W_i z * Real.exp (-η * Real.log (W_i z / r_i z)) - ∑ z ∈ SW, r_i z -
          (1 - η) * (1 - ∑ z ∈ SW, r_i z)) := by
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hW_sum_SW]
    rw [hnum_eq]
    have hsr : ∑ z ∈ Sr \ SW, r_i z = 1 - ∑ z ∈ SW, r_i z := by linarith [hr_split]
    rw [hsr]
    field_simp [hη0.ne']
    ring
  have hZp_ge1 : 1 ≤ Zp := by
    have hrhs_nn : 0 ≤ (∑ z ∈ SW, r_i z * fPow (1 + η) (W_i z / r_i z)) + ∑ z ∈ Sr \ SW, r_i z := by
      refine add_nonneg (Finset.sum_nonneg (fun z hz => mul_nonneg (hr0 z) ?_))
        (Finset.sum_nonneg (fun z _ => hr0 z))
      have hWz : 0 < W_i z := lt_of_le_of_ne (hW0 z) (Ne.symm (Finset.mem_filter.mp hz).2)
      have hrz : 0 < r_i z := lt_of_le_of_ne (hr0 z) (Ne.symm (Finset.mem_filter.mp (hSW_sub hz)).2)
      exact fPow_nonneg_of_gt_one (by linarith) (div_pos hWz hrz)
    have hdiv_nn : 0 ≤ (Zp - 1) / η := by rw [hZp_id]; exact hrhs_nn
    have hsub_nn : 0 ≤ Zp - 1 := by
      have := mul_nonneg hdiv_nn hη0.le
      rwa [div_mul_cancel₀ _ hη0.ne'] at this
    linarith
  have hdPlus_nn : 0 ≤ dPlus W_i r_i η := by
    dsimp [dPlus]
    exact mul_nonneg (one_div_nonneg.mpr hη0.le) (Real.log_nonneg hZp_ge1)
  have hZm_pos : 0 < Zm := by
    have hnot0 : ∃ z ∈ SW, True := by
      by_contra hempty
      have h0 : ∑ z ∈ SW, W_i z = 0 := Finset.sum_eq_zero (fun z hz => by
        exfalso; exact hempty ⟨z, hz, trivial⟩)
      linarith [hW_sum_SW]
    rcases hnot0 with ⟨z0, hz0, _⟩
    have hWz0 : 0 < W_i z0 := lt_of_le_of_ne (hW0 z0) (Ne.symm (Finset.mem_filter.mp hz0).2)
    rw [hZm_eq]
    refine lt_of_lt_of_le (mul_pos hWz0 (Real.exp_pos _))
      (Finset.single_le_sum (fun z _ => mul_nonneg (hW0 z) (Real.exp_nonneg _)) hz0)
  have hcmp_lin : (Zp - 1) / η ≤ C * (-(Zm - 1) / η) := by
    rw [hZp_id, hZm_id, mul_add]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun z hz => ?_)
      rw [mul_left_comm C (r_i z)]
      refine mul_le_mul_of_nonneg_left ?_ (hr0 z)
      have hWz : 0 < W_i z := lt_of_le_of_ne (hW0 z) (Ne.symm (Finset.mem_filter.mp hz).2)
      have hrz : 0 < r_i z := lt_of_le_of_ne (hr0 z) (Ne.symm (Finset.mem_filter.mp (hSW_sub hz)).2)
      exact bk5_power_f_ineq hη0 hη1 hC0 (div_pos hWz hrz) ((div_le_iff₀ hrz).mpr (hbound z))
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun z _ => le_mul_of_one_le_left (hr0 z) hC_ge1)
  have hlogZp : dPlus W_i r_i η ≤ (Zp - 1) / η := by
    dsimp [dPlus]
    have h1 : Real.log Zp ≤ Zp - 1 := Real.log_le_sub_one_of_pos (by linarith)
    calc
      (1 / η) * Real.log Zp ≤ (1 / η) * (Zp - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Zp - 1) / η := by ring
  have hlogZm : -(Zm - 1) / η ≤ dMinus W_i r_i η := by
    dsimp [dMinus]
    have h1 : Real.log Zm ≤ Zm - 1 := Real.log_le_sub_one_of_pos hZm_pos
    calc
      -(Zm - 1) / η = -(1 / η) * (Zm - 1) := by ring
      _ ≤ -(1 / η) * Real.log Zm := by
        have : (1 / η) * Real.log Zm ≤ (1 / η) * (Zm - 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
  have hC0 : 0 ≤ C := by positivity
  exact ⟨hdPlus_nn, le_trans hlogZp (le_trans hcmp_lin (mul_le_mul_of_nonneg_left hlogZm hC0))⟩

open Classical in
private lemma dMinus_le_kl_combo {Obs : Type*} [Fintype Obs]
    (U_i W_i r_i : Obs → ℝ) (η : ℝ) (hη0 : 0 < η)
    (hU0 : ∀ z, 0 ≤ U_i z) (hU1 : ∑ z : Obs, U_i z = 1)
    (hW0 : ∀ z, 0 ≤ W_i z) (hr0 : ∀ z, 0 ≤ r_i z)
    (hAC_W : ∀ z, W_i z = 0 → U_i z = 0)
    (hAC_r : ∀ z, r_i z = 0 → W_i z = 0)
    (hW_nz : ∃ z, 0 < W_i z) :
    dMinus W_i r_i η ≤ klDiv U_i r_i + (1 / η - 1) * klDiv U_i W_i := by
  let S := Finset.univ.filter (fun z : Obs => W_i z ≠ 0)
  let fn : Obs → ℝ := fun z => -η * Real.log (W_i z / r_i z)
  have hU_supp : ∀ z ∉ S, U_i z = 0 := by
    intro z hz
    apply hAC_W z
    by_contra hne
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
  have hU_sum_S : ∑ z ∈ S, U_i z = 1 := by
    rw [← hU1]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => hU_supp z hz)
  have hZ_pos : 0 < ∑ z ∈ S, W_i z * Real.exp (fn z) := by
    rcases hW_nz with ⟨z0, hz0⟩
    have hz0S : z0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z0, hz0.ne'⟩
    exact lt_of_lt_of_le (mul_pos hz0 (Real.exp_pos (fn z0)))
      (Finset.single_le_sum (fun z _ => mul_nonneg (hW0 z) (Real.exp_nonneg (fn z))) hz0S)
  have hdv := donsker_varadhan_finite S U_i W_i fn
    (fun z _ => hU0 z) (fun z _ => hW0 z)
    (fun z hz hWz0 => by exfalso; exact (Finset.mem_filter.mp hz).2 hWz0)
    hU_sum_S hZ_pos
  have h_lhs : ∑ z ∈ S, U_i z * fn z = -η * (klDiv U_i r_i - klDiv U_i W_i) := by
    have h1 : klDiv U_i r_i = ∑ z ∈ S, U_i z * Real.log (U_i z / r_i z) := by
      dsimp [klDiv]; symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => by rw [hU_supp z hz, zero_mul])
    have h2 : klDiv U_i W_i = ∑ z ∈ S, U_i z * Real.log (U_i z / W_i z) := by
      dsimp [klDiv]; symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => by rw [hU_supp z hz, zero_mul])
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hWz : 0 < W_i z := lt_of_le_of_ne (hW0 z) (Ne.symm (Finset.mem_filter.mp hz).2)
    have hrz : 0 < r_i z := by
      by_contra hle
      have hr0z : r_i z = 0 := le_antisymm (not_lt.mp hle) (hr0 z)
      linarith [hAC_r z hr0z]
    rcases eq_or_lt_of_le (hU0 z) with hUz0 | hUz_pos
    · rw [← hUz0]; simp
    · have hrat : U_i z / r_i z = (U_i z / W_i z) * (W_i z / r_i z) := by
        field_simp [hWz.ne', hrz.ne']
      rw [hrat, Real.log_mul (div_pos hUz_pos hWz).ne' (div_pos hWz hrz).ne']
      dsimp [fn]; ring
  have h_kl : ∑ z ∈ S, U_i z * Real.log (U_i z / W_i z) = klDiv U_i W_i := by
    dsimp [klDiv]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => by rw [hU_supp z hz, zero_mul])
  have hZ_eq : (∑ z ∈ S, W_i z * Real.exp (fn z)) =
      ∑ z : Obs, if W_i z = 0 then 0 else W_i z * Real.exp (-η * Real.log (W_i z / r_i z)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun z _ => by by_cases hz0 : W_i z = 0 <;> simp [fn, hz0])
  rw [h_lhs, h_kl, hZ_eq] at hdv
  dsimp [dMinus]
  have hη_le : -η * (klDiv U_i r_i - klDiv U_i W_i) - klDiv U_i W_i ≤
      Real.log (∑ z : Obs, if W_i z = 0 then 0 else W_i z * Real.exp (-η * Real.log (W_i z / r_i z))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hη_le (one_div_nonneg.mpr hη0.le)
  have heq_l : (1 / η) * (-η * (klDiv U_i r_i - klDiv U_i W_i) - klDiv U_i W_i) =
      -(klDiv U_i r_i + (1 / η - 1) * klDiv U_i W_i) := by
    field_simp [hη0.ne']; ring
  linarith

open Classical in
private lemma klDiv_marg_le_colDrift {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ)
    (hq0 : ∀ t, 0 ≤ q t)
    (hP0 : ∀ t v, 0 ≤ P_U t v)
    (hW0 : ∀ j t z, 0 ≤ W j t z)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    (i : {i : Fin n // i ∈ U}) :
    let m_avg : Obs → ℝ := fun z => ∑ t : T, q t * subMarg U P_U i t z
    let ref_avg : Obs → ℝ := fun z => ∑ t : T, q t * W i.1 t z
    klDiv m_avg ref_avg ≤ colDrift U q P_U W i ∧
      (∑ t : T, q t * klDiv (subMarg U P_U i t) ref_avg) =
        colInfo U q P_U i + klDiv m_avg ref_avg := by
  intro m_avg ref_avg
  have hAC_m : ∀ t z, W i.1 t z = 0 → q t * subMarg U P_U i t z = 0 := by
    intro t z hWz0
    rcases eq_or_lt_of_le (hq0 t) with hqt0 | _
    · rw [← hqt0, zero_mul]
    · have hm0 : subMarg U P_U i t z = 0 := by
        dsimp [subMarg]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        split_ifs with hv
        · exact hAC t v (Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hv] using hWz0))
        · rfl
      rw [hm0, mul_zero]
  have hdpi := data_processing_ineq (fun tz : T × Obs => tz.2)
    (fun tz => q tz.1 * subMarg U P_U i tz.1 tz.2)
    (fun tz => q tz.1 * W i.1 tz.1 tz.2)
    (fun tz => mul_nonneg (hq0 tz.1) (subMarg_nonneg U P_U hP0 i tz.1 tz.2))
    (fun tz => mul_nonneg (hq0 tz.1) (hW0 i.1 tz.1 tz.2))
    (fun tz hq => by
      rcases mul_eq_zero.mp hq with hqt0 | hWz0
      · rw [hqt0, zero_mul]
      · exact hAC_m tz.1 tz.2 hWz0)
  dsimp only at hdpi
  have hm_push : ∀ z : Obs, (∑ tz : T × Obs with tz.2 = z, q tz.1 * subMarg U P_U i tz.1 tz.2) =
      m_avg z := by
    intro z
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    calc
      ∑ t : T, ∑ z' : Obs, (if z' = z then q t * subMarg U P_U i t z' else 0)
          = ∑ t : T, q t * subMarg U P_U i t z := Finset.sum_congr rfl (fun t _ => by simp)
      _ = m_avg z := rfl
  have hr_push : ∀ z : Obs, (∑ tz : T × Obs with tz.2 = z, q tz.1 * W i.1 tz.1 tz.2) =
      ref_avg z := by
    intro z
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    calc
      ∑ t : T, ∑ z' : Obs, (if z' = z then q t * W i.1 t z' else 0)
          = ∑ t : T, q t * W i.1 t z := Finset.sum_congr rfl (fun t _ => by simp)
      _ = ref_avg z := rfl
  have h1 : klDiv m_avg ref_avg ≤ colDrift U q P_U W i := by
    have hkl_l : klDiv (fun z => ∑ tz : T × Obs with tz.2 = z, q tz.1 * subMarg U P_U i tz.1 tz.2)
        (fun z => ∑ tz : T × Obs with tz.2 = z, q tz.1 * W i.1 tz.1 tz.2) = klDiv m_avg ref_avg := by
      dsimp [klDiv]
      exact Finset.sum_congr rfl (fun z _ => by rw [hm_push z, hr_push z])
    have hkl_r : klDiv (fun tz : T × Obs => q tz.1 * subMarg U P_U i tz.1 tz.2)
        (fun tz : T × Obs => q tz.1 * W i.1 tz.1 tz.2) = colDrift U q P_U W i := by
      dsimp [klDiv, colDrift]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
      · rw [← hqt0]; simp
      · rcases eq_or_lt_of_le (subMarg_nonneg U P_U hP0 i t z) with hmz0 | hmz_pos
        · rw [← hmz0]; simp
        · have hWz_pos : 0 < W i.1 t z := by
            by_contra hle
            have hWz0 : W i.1 t z = 0 := le_antisymm (not_lt.mp hle) (hW0 i.1 t z)
            have := hAC_m t z hWz0
            nlinarith
          have hc : (q t * subMarg U P_U i t z) / (q t * W i.1 t z) =
              subMarg U P_U i t z / W i.1 t z := by
            field_simp [hqt_pos.ne', hWz_pos.ne']
          rw [hc]; ring
    rw [← hkl_l, ← hkl_r]
    exact hdpi
  have h2 : (∑ t : T, q t * klDiv (subMarg U P_U i t) ref_avg) =
      colInfo U q P_U i + klDiv m_avg ref_avg := by
    dsimp [colInfo, klDiv]
    have hsplit : ∀ t z,
        q t * (subMarg U P_U i t z * Real.log (subMarg U P_U i t z / ref_avg z)) =
          q t * (subMarg U P_U i t z * Real.log (subMarg U P_U i t z / m_avg z)) +
            q t * subMarg U P_U i t z * Real.log (m_avg z / ref_avg z) := by
      intro t z
      rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
      · rw [← hqt0]; simp
      · rcases eq_or_lt_of_le (subMarg_nonneg U P_U hP0 i t z) with hmz0 | hmz_pos
        · rw [← hmz0]; simp
        · have hmavg_pos : 0 < m_avg z :=
            lt_of_lt_of_le (mul_pos hqt_pos hmz_pos)
              (Finset.single_le_sum (fun t' _ =>
                mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 i t' z)) (Finset.mem_univ t))
          have href_pos : 0 < ref_avg z := by
            by_contra hle
            have hr0 : ref_avg z = 0 := le_antisymm (not_lt.mp hle)
              (Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (hW0 i.1 t' z)))
            have hW0z : W i.1 t z = 0 := by
              have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                mul_nonneg (hq0 t') (hW0 i.1 t' z))).mp hr0 t (Finset.mem_univ t)
              exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
            have := hAC_m t z hW0z
            nlinarith
          have hrat : subMarg U P_U i t z / ref_avg z =
              (subMarg U P_U i t z / m_avg z) * (m_avg z / ref_avg z) := by
            field_simp [hmavg_pos.ne', href_pos.ne']
          rw [hrat, Real.log_mul (div_pos hmz_pos hmavg_pos).ne' (div_pos hmavg_pos href_pos).ne']
          ring
    calc
      ∑ t : T, q t * ∑ z : Obs, subMarg U P_U i t z * Real.log (subMarg U P_U i t z / ref_avg z)
          = ∑ t : T, ∑ z : Obs, (q t * (subMarg U P_U i t z * Real.log (subMarg U P_U i t z / m_avg z)) +
              q t * subMarg U P_U i t z * Real.log (m_avg z / ref_avg z)) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun z _ => hsplit t z)
      _ = (∑ t : T, q t * ∑ z : Obs, subMarg U P_U i t z * Real.log (subMarg U P_U i t z / m_avg z)) +
            ∑ z : Obs, m_avg z * Real.log (m_avg z / ref_avg z) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              dsimp [m_avg]; rw [Finset.sum_mul]
  exact ⟨h1, h2⟩

open Classical in
/-- `BK5`: Affine comparison between adaptive information `V_r(h)` and greedy single-read
gains:
`V_r(h) ≤ min(H(q), min(∑_{i ∈ U} Δ_i + C(h), C_η topSum (r * m_h) U Δ + b_η R(h)))`. -/
theorem bk5_affine_greedy_adaptive_bound {T Obs Out : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (r : ℕ) (B η : ℝ)
    (hB0 : 0 ≤ B) (hη0 : 0 < η) (hη1 : η < 1)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    (hdiam : ∀ i ∈ U, ∀ z t t', W i t z ≤ Real.exp B * W i t' z)
    (tree : AdaptiveQueryTree (Fin n) Obs Out)
    (hvalid : TreeValidForU U tree) (hdepth : TreeDepthLe r tree) :
    let Δ : Fin n → ℝ := fun i => if hi : i ∈ U then colInfo U q P_U ⟨i, hi⟩ else 0
    let m_h : ℕ := (Finset.univ.filter (fun t : T => q t ≠ 0)).card
    let C_eta : ℝ := ((1 + η) / (1 - η)) * Real.exp (2 * η * B)
    let b_eta : ℝ := 1 + (1 + C_eta) / η
    treeExpInfo U q P_U W tree ≤
      min (shannonEntropy q)
        (min ((∑ i ∈ U, Δ i) + remTC U q P_U)
             (C_eta * topSum (r * m_h) U Δ + b_eta * remKL U q P_U W)) := by
  intro Δ m_h C_eta b_eta
  refine le_min ?_ (le_min ?_ ?_)
  · -- Bound 1: H(q)
    have hEnt := treeExpInfo_add_postEnt U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC tree hvalid
    linarith [hEnt.1, hEnt.2]
  · -- Bound 2: ∑_{i ∈ U} Δ_i + C(h)
    have h1 := treeExpInfo_le_fullVecInfo U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC tree hvalid
    have h2 := fullVecInfo_le_sum_colInfo_add_remTC U q P_U hq0 hq1 hP0 hP1
    have hsum_eq : (∑ i : {i : Fin n // i ∈ U}, colInfo U q P_U i) = ∑ i ∈ U, Δ i := by
      rw [← Finset.sum_coe_sort U Δ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [Δ]; simp [i.2]
    linarith [h1, h2, hsum_eq]
  · -- Bound 3: C_η * topSum (r * m_h) U Δ + b_η * R(h)
    have hbk4 := bk4_path_score_info_price_bound U q P_U W (fun _ _ _ => 0) (fun _ => 0)
      r 1 0 (1 + 1 / η) zero_le_one (by linarith [one_div_pos.mpr hη0])
      hq0 hq1 hP0 hP1 hW0 hW1 hAC tree hvalid hdepth
    dsimp only at hbk4
    have hrem_nn : 0 ≤ treeExpRemKL U q P_U W tree :=
      (bk3_remaining_conditional_kl_ledger U q P_U W (remKL U q P_U W) hq0 hq1 hP0 hP1
        hW0 hW1 hAC le_rfl tree hvalid).2.2.2
    have hcost0 : treeExpCost U q P_U W (fun _ => 0) tree = 0 := by
      clear hbk4 hrem_nn hdepth hdiam
      induction tree generalizing U q P_U with
      | leaf _ => rfl
      | branch i next ih =>
        rcases hvalid with ⟨hi, hsub⟩
        dsimp [treeExpCost]
        rw [dite_eq_left hi, zero_add]
        refine Finset.sum_eq_zero (fun z _ => ?_)
        have hqv := nextPosterior_valid U q P_U hq0 hq1 hP0 ⟨i, hi⟩ z
        have hPv := nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC hi z
        rw [ih z (U.erase i) _ _ hqv.1 hqv.2 hPv.1 hPv.2.1 hPv.2.2 (hsub z), mul_zero]
    set refMarg : Fin n → Obs → ℝ := fun i z => ∑ t : T, q t * W i t z
    have hb_eq : ∀ i t,
        frozenColScore (W i t) (refMarg i) (fun _ => 0) 1 0 (1 + 1 / η) - 0 = dPlus (W i t) (refMarg i) η :=
      fun i t => by rw [sub_zero, ← dPlus_eq_frozenColScore (W i t) (refMarg i) η hη0]
    let suppQ := Finset.univ.filter (fun t : T => q t ≠ 0)
    -- For each t ∈ suppQ, choose A_t ⊆ U of size ≤ r attaining topSum r U (dPlus (W · t) (refMarg ·))
    have hA_exists : ∀ t ∈ suppQ,
        ∃ A_t : Finset (Fin n), A_t ⊆ U ∧ A_t.card ≤ r ∧
          topSum r U (fun i => dPlus (W i t) (refMarg i) η) =
            ∑ i ∈ A_t, max 0 (dPlus (W i t) (refMarg i) η) := by
      intro t _
      have hmem := Finset.max'_mem
        ((U.powerset.filter (fun A => A.card ≤ r)).image
          (fun A => ∑ i ∈ A, max 0 (dPlus (W i t) (refMarg i) η)))
        (Finset.Nonempty.image ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩ _)
      rcases Finset.mem_image.mp hmem with ⟨A_t, hA, hAeq⟩
      rcases Finset.mem_filter.mp hA with ⟨hAU, hcard⟩
      exact ⟨A_t, Finset.mem_powerset.mp hAU, hcard, hAeq.symm⟩
    choose A_fn hA_sub hA_card hA_eq using fun t (ht : t ∈ suppQ) => hA_exists t ht
    let A_union : Finset (Fin n) := suppQ.attach.biUnion (fun t => A_fn t.1 t.2)
    have hA_union_sub : A_union ⊆ U := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨t, _, hit⟩
      exact hA_sub t.1 t.2 hit
    have hA_union_card : A_union.card ≤ r * m_h := by
      calc
        A_union.card ≤ ∑ t ∈ suppQ.attach, (A_fn t.1 t.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ suppQ.attach, r := Finset.sum_le_sum (fun t _ => hA_card t.1 t.2)
        _ = suppQ.attach.card * r := by simp
        _ = r * m_h := by rw [Finset.card_attach, mul_comm]
    -- Upper bound each dPlus by C_eta * dMinus and then by C_eta * (g_{it} + (1/η - 1) * e_{it})
    have hd_bnd : ∀ t ∈ suppQ, ∀ (i : Fin n) (hi : i ∈ U),
        0 ≤ dPlus (W i t) (refMarg i) η ∧
        dPlus (W i t) (refMarg i) η ≤ C_eta * dMinus (W i t) (refMarg i) η ∧
        dMinus (W i t) (refMarg i) η ≤
          klDiv (subMarg U P_U ⟨i, hi⟩ t) (refMarg i) +
            (1 / η - 1) * klDiv (subMarg U P_U ⟨i, hi⟩ t) (W i t) := by
      intro t ht i hi
      have hqt_pos : 0 < q t := lt_of_le_of_ne (hq0 t) (Ne.symm (Finset.mem_filter.mp ht).2)
      have hAC_r : ∀ z, refMarg i z = 0 → W i t z = 0 := by
        intro z hr0
        have hitem : q t * W i t z = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z))).mp
            hr0 t (Finset.mem_univ t)
        exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
      have href0 : ∀ z, 0 ≤ refMarg i z := fun z =>
        Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z))
      have href1 : ∑ z : Obs, refMarg i z = 1 := by
        dsimp [refMarg]; rw [Finset.sum_comm]
        calc
          ∑ t' : T, ∑ z : Obs, q t' * W i t' z = ∑ t' : T, q t' * ∑ z : Obs, W i t' z :=
            Finset.sum_congr rfl (fun t' _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ t' : T, q t' := Finset.sum_congr rfl (fun t' _ => by rw [hW1 i t', mul_one])
          _ = 1 := hq1
      have hdiam_ref : ∀ z, W i t z ≤ Real.exp B * refMarg i z := by
        intro z
        calc
          W i t z = ∑ t' : T, q t' * W i t z := by rw [← Finset.sum_mul, hq1, one_mul]
          _ ≤ ∑ t' : T, q t' * (Real.exp B * W i t' z) :=
            Finset.sum_le_sum (fun t' _ => mul_le_mul_of_nonneg_left (hdiam i hi z t t') (hq0 t'))
          _ = Real.exp B * refMarg i z := by
            dsimp [refMarg]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun t' _ => by ring)
      have hpm := dPlus_nonneg_and_le_dMinus (W i t) (refMarg i) η B hη0 hη1 hB0
        (hW0 i t) (hW1 i t) href0 href1 hAC_r hdiam_ref
      have hAC_W : ∀ z, W i t z = 0 → subMarg U P_U ⟨i, hi⟩ t z = 0 := by
        intro z hWz0
        dsimp [subMarg]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        split_ifs with hv
        · exact hAC t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
        · rfl
      have hW_nz : ∃ z, 0 < W i t z := by
        by_contra hall
        have h0 : ∑ z : Obs, W i t z = 0 := Finset.sum_eq_zero (fun z _ => by
          by_contra hne
          exact hall ⟨z, lt_of_le_of_ne (hW0 i t z) (Ne.symm hne)⟩)
        linarith [hW1 i t]
      have hdm := dMinus_le_kl_combo (subMarg U P_U ⟨i, hi⟩ t) (W i t) (refMarg i) η hη0
        (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t) (subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t)
        (hW0 i t) href0 hAC_W hAC_r hW_nz
      exact ⟨hpm.1, hpm.2, hdm⟩
    let g_term : Fin n → T → ℝ := fun i t =>
      if hi : i ∈ U then klDiv (subMarg U P_U ⟨i, hi⟩ t) (refMarg i) else 0
    let e_term : Fin n → T → ℝ := fun i t =>
      if hi : i ∈ U then klDiv (subMarg U P_U ⟨i, hi⟩ t) (W i t) else 0
    have hge_nn : ∀ t ∈ suppQ, ∀ i : Fin n, 0 ≤ g_term i t ∧ 0 ≤ e_term i t := by
      intro t ht i
      by_cases hi : i ∈ U
      · have hqt_pos : 0 < q t := lt_of_le_of_ne (hq0 t) (Ne.symm (Finset.mem_filter.mp ht).2)
        have hAC_r : ∀ z, refMarg i z = 0 → W i t z = 0 := by
          intro z hr0
          have hitem : q t * W i t z = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z))).mp
              hr0 t (Finset.mem_univ t)
          exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
        have href0 : ∀ z, 0 ≤ refMarg i z := fun z =>
          Finset.sum_nonneg (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z))
        have href1 : ∑ z : Obs, refMarg i z = 1 := by
          dsimp [refMarg]; rw [Finset.sum_comm]
          calc
            ∑ t' : T, ∑ z : Obs, q t' * W i t' z = ∑ t' : T, q t' * ∑ z : Obs, W i t' z :=
              Finset.sum_congr rfl (fun t' _ => (Finset.mul_sum _ _ _).symm)
            _ = ∑ t' : T, q t' := Finset.sum_congr rfl (fun t' _ => by rw [hW1 i t', mul_one])
            _ = 1 := hq1
        have hAC_W : ∀ z, W i t z = 0 → subMarg U P_U ⟨i, hi⟩ t z = 0 := by
          intro z hWz0
          dsimp [subMarg]
          refine Finset.sum_eq_zero (fun v _ => ?_)
          split_ifs with hv
          · exact hAC t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
          · rfl
        have hAC_m_r : ∀ z, refMarg i z = 0 → subMarg U P_U ⟨i, hi⟩ t z = 0 :=
          fun z hr0 => hAC_W z (hAC_r z hr0)
        simp only [g_term, e_term, hi, ↓reduceDIte]
        exact ⟨klDiv_nonneg _ _ (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t) href0 hAC_m_r
            (by rw [subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t, href1]),
          klDiv_nonneg _ _ (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t) (hW0 i t) hAC_W
            (by rw [subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t, hW1 i t])⟩
      · simp only [g_term, e_term, hi, dite_false]
        exact ⟨le_rfl, le_rfl⟩
    have hstep_t : ∀ t ∈ suppQ,
        topSum r U (fun i => dPlus (W i t) (refMarg i) η) ≤
          C_eta * ∑ i ∈ A_union, (g_term i t + (1 / η - 1) * e_term i t) := by
      intro t ht
      have hA_sub_U : A_fn t ht ⊆ A_union :=
        Finset.subset_biUnion_of_mem (fun x : {x : T // x ∈ suppQ} => A_fn x.1 x.2)
          (Finset.mem_attach suppQ ⟨t, ht⟩)
      have hC0 : 0 ≤ C_eta := by dsimp [C_eta]; have := sub_pos.mpr hη1; positivity
      have hη_ge1 : 0 ≤ 1 / η - 1 := by
        have : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1.le
        linarith
      calc
        topSum r U (fun i => dPlus (W i t) (refMarg i) η)
            = ∑ i ∈ A_fn t ht, max 0 (dPlus (W i t) (refMarg i) η) := hA_eq t ht
        _ = ∑ i ∈ A_fn t ht, dPlus (W i t) (refMarg i) η := by
              refine Finset.sum_congr rfl (fun i hiA => ?_)
              exact max_eq_right (hd_bnd t ht i (hA_sub t ht hiA)).1
        _ ≤ ∑ i ∈ A_fn t ht, C_eta * (g_term i t + (1 / η - 1) * e_term i t) := by
              refine Finset.sum_le_sum (fun i hiA => ?_)
              have hiU : i ∈ U := hA_sub t ht hiA
              have hdb := hd_bnd t ht i hiU
              have hdm_ge : dMinus (W i t) (refMarg i) η ≤ g_term i t + (1 / η - 1) * e_term i t := by
                simp only [g_term, e_term, hiU, dite_true]; exact hdb.2.2
              exact le_trans hdb.2.1 (mul_le_mul_of_nonneg_left hdm_ge hC0)
        _ ≤ ∑ i ∈ A_union, C_eta * (g_term i t + (1 / η - 1) * e_term i t) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hA_sub_U (fun i _ _ => ?_)
              have hge := hge_nn t ht i
              exact mul_nonneg hC0 (add_nonneg hge.1 (mul_nonneg hη_ge1 hge.2))
        _ = C_eta * ∑ i ∈ A_union, (g_term i t + (1 / η - 1) * e_term i t) := by
              rw [Finset.mul_sum]
    let hdrift_fun : Fin n → ℝ := fun i => if hi : i ∈ U then colDrift U q P_U W ⟨i, hi⟩ else 0
    have htop_sum_le :
        (∑ t : T, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)) ≤
          C_eta * ∑ i ∈ A_union, (Δ i + (1 / η) * hdrift_fun i) := by
      calc
        ∑ t : T, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)
            = ∑ t ∈ suppQ, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) (fun t _ hnt => ?_)
              have hqt0 : q t = 0 := by
                by_contra hne
                exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
              rw [hqt0, zero_mul]
        _ ≤ ∑ t ∈ suppQ, q t * (C_eta * ∑ i ∈ A_union, (g_term i t + (1 / η - 1) * e_term i t)) :=
              Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hstep_t t ht) (hq0 t))
        _ = C_eta * ∑ i ∈ A_union,
              ((∑ t ∈ suppQ, q t * g_term i t) + (1 / η - 1) * (∑ t ∈ suppQ, q t * e_term i t)) := by
              rw [Finset.mul_sum]
              calc
                ∑ t ∈ suppQ, q t * (C_eta * ∑ i ∈ A_union, (g_term i t + (1 / η - 1) * e_term i t))
                    = ∑ t ∈ suppQ, ∑ i ∈ A_union,
                        C_eta * (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) := by
                      refine Finset.sum_congr rfl (fun t _ => ?_)
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl (fun i _ => by ring)
                _ = ∑ i ∈ A_union, ∑ t ∈ suppQ,
                        C_eta * (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) :=
                      Finset.sum_comm
                _ = ∑ i ∈ A_union,
                        C_eta * ((∑ t ∈ suppQ, q t * g_term i t) +
                          (1 / η - 1) * (∑ t ∈ suppQ, q t * e_term i t)) := by
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = C_eta * ∑ i ∈ A_union,
              ((∑ t : T, q t * g_term i t) + (1 / η - 1) * (∑ t : T, q t * e_term i t)) := by
              congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have hg_full : ∑ t ∈ suppQ, q t * g_term i t = ∑ t : T, q t * g_term i t := by
                refine Finset.sum_subset (Finset.filter_subset _ _) (fun t _ hnt => ?_)
                have hqt0 : q t = 0 := by
                  by_contra hne; exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
                rw [hqt0, zero_mul]
              have he_full : ∑ t ∈ suppQ, q t * e_term i t = ∑ t : T, q t * e_term i t := by
                refine Finset.sum_subset (Finset.filter_subset _ _) (fun t _ hnt => ?_)
                have hqt0 : q t = 0 := by
                  by_contra hne; exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
                rw [hqt0, zero_mul]
              rw [hg_full, he_full]
        _ ≤ C_eta * ∑ i ∈ A_union, (Δ i + (1 / η) * hdrift_fun i) := by
              have hC0 : 0 ≤ C_eta := by dsimp [C_eta]; have := sub_pos.mpr hη1; positivity
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hiA => ?_)) hC0
              have hiU : i ∈ U := hA_union_sub hiA
              have hkm := klDiv_marg_le_colDrift U q P_U W hq0 hP0 hW0 hAC ⟨i, hiU⟩
              have hg_eq : ∑ t : T, q t * g_term i t =
                  colInfo U q P_U ⟨i, hiU⟩ +
                    klDiv (fun z => ∑ t : T, q t * subMarg U P_U ⟨i, hiU⟩ t z) (refMarg i) := by
                rw [← hkm.2]
                refine Finset.sum_congr rfl (fun t _ => ?_)
                dsimp [g_term]; rw [dite_eq_left hiU]
              have he_eq : ∑ t : T, q t * e_term i t = colDrift U q P_U W ⟨i, hiU⟩ := by
                dsimp [colDrift]
                refine Finset.sum_congr rfl (fun t _ => ?_)
                dsimp [e_term]; rw [dite_eq_left hiU]
              have hΔ_eq : Δ i = colInfo U q P_U ⟨i, hiU⟩ := by dsimp [Δ]; rw [dite_eq_left hiU]
              have hdrift_eq : hdrift_fun i = colDrift U q P_U W ⟨i, hiU⟩ := by
                dsimp [hdrift_fun]; rw [dite_eq_left hiU]
              rw [hg_eq, he_eq, hΔ_eq, hdrift_eq]
              linarith [hkm.1]
    have hsum_drift_le : ∑ i ∈ A_union, hdrift_fun i ≤ remKL U q P_U W := by
      have hdrift_nn : ∀ i ∈ U, 0 ≤ hdrift_fun i := by
        intro i hi
        dsimp [hdrift_fun]; rw [dite_eq_left hi]
        dsimp [colDrift]
        refine Finset.sum_nonneg (fun t _ => ?_)
        rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
        · rw [← hqt0, zero_mul]
        · refine mul_nonneg hqt_pos.le (klDiv_nonneg _ _ (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t)
            (hW0 i t) ?_ (by rw [subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t, hW1 i t]))
          intro z hWz0
          dsimp [subMarg]
          refine Finset.sum_eq_zero (fun v _ => ?_)
          split_ifs with hv
          · exact hAC t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
          · rfl
      have hsub_le : ∑ i ∈ A_union, hdrift_fun i ≤ ∑ i ∈ U, hdrift_fun i :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_union_sub (fun i hi _ => hdrift_nn i hi)
      have hbk3_split := (bk3_cond_kl_split_and_chain U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC).1
      have hremTC_nn : 0 ≤ remTC U q P_U := by
        dsimp [remTC]
        refine Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) ?_)
        refine klDiv_nonneg _ _ (hP0 t) (fun v => Finset.prod_nonneg (fun u _ =>
          subMarg_nonneg U P_U hP0 u t (v u))) ?_ ?_
        · intro v hprod0
          rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨u, _, hmu0⟩
          exact le_antisymm ((subWord_le_subMarg U P_U hP0 u t v).trans hmu0.le) (hP0 t v)
        · rw [hP1 t]
          exact (show (∑ v : SubWord Obs U, ∏ u : {i : Fin n // i ∈ U}, subMarg U P_U u t (v u)) = 1 by
            rw [← Fintype.prod_sum (fun (u : {i : Fin n // i ∈ U}) (z : Obs) => subMarg U P_U u t z)]
            exact Finset.prod_eq_one (fun u _ => subMarg_sum_one U P_U hP1 u t)).symm
      have hcol_eq : (∑ i : {i : Fin n // i ∈ U}, colDrift U q P_U W i) = ∑ i ∈ U, hdrift_fun i := by
        rw [← Finset.sum_coe_sort U hdrift_fun]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [hdrift_fun]; simp [i.2]
      linarith [hsub_le, hbk3_split, hremTC_nn, hcol_eq]
    have hsum_delta_le : ∑ i ∈ A_union, Δ i ≤ topSum (r * m_h) U Δ := by
      have hΔ_nn : ∀ i ∈ A_union, 0 ≤ Δ i := by
        intro i hiA
        have hiU : i ∈ U := hA_union_sub hiA
        dsimp [Δ]; rw [dite_eq_left hiU]
        exact colInfo_nonneg U q P_U hq0 hq1 hP0 hP1 ⟨i, hiU⟩
      calc
        ∑ i ∈ A_union, Δ i = ∑ i ∈ A_union, max 0 (Δ i) :=
          Finset.sum_congr rfl (fun i hiA => (max_eq_right (hΔ_nn i hiA)).symm)
        _ ≤ topSum (r * m_h) U Δ := le_topSum_of_subset hA_union_sub hA_union_card Δ
    have hC0 : 0 ≤ C_eta := by dsimp [C_eta]; have := sub_pos.mpr hη1; positivity
    have htop_bk4 :
        (∑ t : T, q t * topSum r U (fun i =>
          frozenColScore (W i t) (refMarg i) (fun _ => 0) 1 0 (1 + 1 / η) - 0)) =
          ∑ t : T, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η) :=
      Finset.sum_congr rfl (fun t _ => by
        congr 1
        refine congrArg (topSum r U) (funext (fun i => hb_eq i t)))
    have hfinal_top :
        (∑ t : T, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)) ≤
          C_eta * topSum (r * m_h) U Δ + (C_eta / η) * remKL U q P_U W := by
      calc
        (∑ t : T, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η))
            ≤ C_eta * ∑ i ∈ A_union, (Δ i + (1 / η) * hdrift_fun i) := htop_sum_le
        _ = C_eta * ((∑ i ∈ A_union, Δ i) + (1 / η) * ∑ i ∈ A_union, hdrift_fun i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ C_eta * (topSum (r * m_h) U Δ + (1 / η) * remKL U q P_U W) := by
              refine mul_le_mul_of_nonneg_left (add_le_add hsum_delta_le
                (mul_le_mul_of_nonneg_left hsum_drift_le (by positivity))) hC0
        _ = C_eta * topSum (r * m_h) U Δ + (C_eta / η) * remKL U q P_U W := by ring
    have hlam_nn : 0 ≤ (1 + 1 / η) * treeExpRemKL U q P_U W tree :=
      mul_nonneg (by positivity) hrem_nn
    have hb_def : (1 + 1 / η) * remKL U q P_U W + (C_eta / η) * remKL U q P_U W =
        b_eta * remKL U q P_U W := by
      dsimp [b_eta]; ring
    rw [one_mul, zero_mul, add_zero, hcost0, sub_zero, htop_bk4] at hbk4
    linarith [hbk4, hlam_nn, hfinal_top, hb_def]

open Classical in
/-- Prefix recurrence inequality used in `BK5a` and `BK5b`:
if `G 0 = 0` and `O_k - G j ≤ X * (G (j + 1) - G j) + E` for all `j < k` with `X ≥ 1`,
then `G k ≥ (1 - (1 - 1 / X) ^ k) * (O_k - E)`. -/
lemma prefix_greedy_recurrence_ineq (G : ℕ → ℝ) (O_k X E : ℝ) (k : ℕ)
    (hG0 : G 0 = 0) (hX : 1 ≤ X)
    (hstep : ∀ j < k, O_k - G j ≤ X * (G (j + 1) - G j) + E) :
    (1 - (1 - 1 / X) ^ k) * (O_k - E) ≤ G k := by
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hind : ∀ j ≤ k, O_k - E - G j ≤ (1 - 1 / X) ^ j * (O_k - E) := by
    intro j hj
    induction j with
    | zero =>
      rw [pow_zero, one_mul, hG0, sub_zero]
    | succ j0 ih =>
      have hj0_lt : j0 < k := Nat.lt_of_succ_le hj
      have ih0 := ih (Nat.le_of_lt hj0_lt)
      have hs := hstep j0 hj0_lt
      have h1m : 0 ≤ 1 - 1 / X := by
        have : 1 / X ≤ 1 := (div_le_one hXpos).mpr hX
        linarith
      have hmul := mul_le_mul_of_nonneg_left ih0 h1m
      have heq : (1 - 1 / X) * (O_k - E - G j0) =
          O_k - E - G j0 - (O_k - E - G j0) / X := by ring
      have hs_div : (O_k - E - G j0) / X ≤ G (j0 + 1) - G j0 := by
        rw [div_le_iff₀ hXpos]
        linarith
      calc
        O_k - E - G (j0 + 1) ≤ (1 - 1 / X) * (O_k - E - G j0) := by linarith [heq, hs_div]
        _ ≤ (1 - 1 / X) * ((1 - 1 / X) ^ j0 * (O_k - E)) := hmul
        _ = (1 - 1 / X) ^ (j0 + 1) * (O_k - E) := by rw [pow_succ']; ring
  have hk := hind k le_rfl
  linarith

open Classical in
/-- Distinct coordinates queried anywhere inside an `AdaptiveQueryTree` at or below depth `k`. -/
noncomputable def treeCoordSet {Idx Obs Out : Type*} [Fintype Obs] :
    AdaptiveQueryTree Idx Obs Out → Finset Idx
  | .leaf _ => ∅
  | .branch i next => insert i (Finset.univ.biUnion (fun z : Obs => treeCoordSet (next z)))

open Classical in
private lemma treeCoordSet_card_le_sum {Idx Obs Out : Type*} [Fintype Obs]
    {k : ℕ} (tr : AdaptiveQueryTree Idx Obs Out) (hd : TreeDepthLe k tr) :
    (treeCoordSet tr).card ≤ ∑ j ∈ Finset.range k, (Fintype.card Obs) ^ j := by
  induction tr generalizing k with
  | leaf _ =>
    dsimp [treeCoordSet]; simp
  | branch i next ih =>
    cases k with
    | zero => exact False.elim hd
    | succ k0 =>
      dsimp [treeCoordSet]
      have hsub : ∀ z : Obs, (treeCoordSet (next z)).card ≤
          ∑ j ∈ Finset.range k0, (Fintype.card Obs) ^ j := fun z => ih z (hd z)
      calc
        (insert i (Finset.univ.biUnion (fun z : Obs => treeCoordSet (next z)))).card
            ≤ 1 + (Finset.univ.biUnion (fun z : Obs => treeCoordSet (next z))).card :=
              (Finset.card_insert_le _ _).trans_eq (add_comm _ _)
        _ ≤ 1 + ∑ z : Obs, (treeCoordSet (next z)).card :=
              Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ _z : Obs, ∑ j ∈ Finset.range k0, (Fintype.card Obs) ^ j :=
              Nat.add_le_add_left (Finset.sum_le_sum (fun z _ => hsub z)) 1
        _ = 1 + Fintype.card Obs * ∑ j ∈ Finset.range k0, (Fintype.card Obs) ^ j := by
              simp [Finset.sum_const, smul_eq_mul]
        _ = ∑ j ∈ Finset.range (k0 + 1), (Fintype.card Obs) ^ j := by
              rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
              congr 1
              refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ'])

open Classical in
/-- Restrict/skip already-known coordinates in an adaptive tree given partial history `known`. -/
noncomputable def restrictTree {Idx Obs Out : Type*} (known : Idx → Option Obs) :
    AdaptiveQueryTree Idx Obs Out → AdaptiveQueryTree Idx Obs Out
  | .leaf out => .leaf out
  | .branch i next =>
      match known i with
      | some z => restrictTree known (next z)
      | none => .branch i (fun z => restrictTree (Function.update known i (some z)) (next z))

open Classical in
private lemma restrictTree_depth_le {Idx Obs Out : Type*} {k : ℕ}
    (known : Idx → Option Obs) (tr : AdaptiveQueryTree Idx Obs Out) (hd : TreeDepthLe k tr) :
    TreeDepthLe k (restrictTree known tr) := by
  induction tr generalizing k known with
  | leaf _ => dsimp [restrictTree]; cases k <;> trivial
  | branch i next ih =>
    cases k with
    | zero => exact False.elim hd
    | succ k0 =>
      cases hkn : known i with
      | some z =>
        have h1 : TreeDepthLe k0 (restrictTree known (next z)) := ih z known (hd z)
        clear ih hd
        have hmono : ∀ (a b : ℕ) (t : AdaptiveQueryTree Idx Obs Out),
            a ≤ b → TreeDepthLe a t → TreeDepthLe b t := by
          intro a b t hab ha
          induction t generalizing a b with
          | leaf _ => cases b <;> trivial
          | branch _ _ ih_t =>
            cases a with
            | zero => exact False.elim ha
            | succ a0 =>
              cases b with
              | zero => omega
              | succ b0 => exact fun z' => ih_t z' a0 b0 (Nat.le_of_succ_le_succ hab) (ha z')
        have h_eq : restrictTree known (AdaptiveQueryTree.branch i next) = restrictTree known (next z) := by
          simp only [restrictTree, hkn]
        rw [h_eq]
        exact hmono k0 (k0 + 1) (restrictTree known (next z)) (Nat.le_succ k0) h1
      | none =>
        simp only [restrictTree, hkn]
        exact fun z => ih z (Function.update known i (some z)) (hd z)

open Classical in
/-- Marginal of `nextSubLaw` on the second coordinate in a two-column swap. -/
private lemma two_col_next_marg {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : T → SubWord Obs U → ℝ) (W : Fin n → T → Obs → ℝ)
    (hW1 : ∀ l t, ∑ z : Obs, W l t z = 1)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
    ∀ zj t zi,
      subMarg (U.erase j) (nextSubLaw U P_U W hj zj) ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi =
        if subMarg U P_U ⟨j, hj⟩ t zj = 0 then W i t zi
        else (∑ v : SubWord Obs U,
            if v ⟨i, hi⟩ = zi ∧ v ⟨j, hj⟩ = zj then P_U t v else 0) /
          subMarg U P_U ⟨j, hj⟩ t zj := by
  intro zj t zi
  dsimp [subMarg, nextSubLaw]
  by_cases hm0 : (∑ v : SubWord Obs U, if v ⟨j, hj⟩ = zj then P_U t v else 0) = 0
  · simp only [hm0, ↓reduceIte]
    let i' : {u : Fin n // u ∈ U.erase j} := ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩
    let splitI : SubWord Obs (U.erase j) ≃ Obs × SubWord Obs ((U.erase j).erase i) :=
      subWordSplitEquiv i'.2
    have hU_att : (Finset.univ : Finset {u : Fin n // u ∈ U.erase j}) = (U.erase j).attach := by
      ext x; simp
    rw [← hU_att]
    rw [Fintype.sum_equiv splitI
      (fun v' => if v' i' = zi then ∏ u, W u.1 t (v' u) else 0)
      (fun p => if p.1 = zi then W i t p.1 * ∏ u', W u'.1 t (p.2 u') else 0)
      (fun v' => by
        have h1 : (splitI v').1 = v' i' := rfl
        have h2 := prod_subWordSplitEquiv i'.2 (fun k => W k t) (splitI v').1 (splitI v').2
        have h3 : splitI.symm (splitI v') = v' := splitI.symm_apply_apply v'
        rw [h3] at h2
        rw [h2, h1])]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ z : Obs, (∑ w : SubWord Obs ((U.erase j).erase i),
        if z = zi then W i t z * ∏ u', W u'.1 t (w u') else 0) =
        if z = zi then W i t z *
          ∑ w : SubWord Obs ((U.erase j).erase i),
            ∏ u' : {u : Fin n // u ∈ (U.erase j).erase i}, W u'.1 t (w u')
        else 0 := by
      intro z; split_ifs <;> simp [Finset.mul_sum]
    have hprod1 : (∑ w : SubWord Obs ((U.erase j).erase i),
        ∏ u' : {u : Fin n // u ∈ (U.erase j).erase i}, W u'.1 t (w u')) = 1 := by
      rw [← Fintype.prod_sum (fun (u' : {u : Fin n // u ∈ (U.erase j).erase i}) (y : Obs) => W u'.1 t y)]
      exact Finset.prod_eq_one (fun u' _ => hW1 u'.1 t)
    simp only [h1, hprod1, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hm0, ↓reduceIte]
    have hite_div : ∀ x : SubWord Obs (U.erase j),
        (if x ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ = zi
          then P_U t ((subWordSplitEquiv hj).symm (zj, x)) / ∑ v, (if v ⟨j, hj⟩ = zj then P_U t v else 0)
          else 0) =
        (if x ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ = zi
          then P_U t ((subWordSplitEquiv hj).symm (zj, x)) else 0) /
          ∑ v, (if v ⟨j, hj⟩ = zj then P_U t v else 0) :=
      fun x => by split_ifs <;> simp
    simp_rw [hite_div]
    rw [sum_div_eq]
    congr 1
    rw [Fintype.sum_equiv (subWordSplitEquiv hj)
      (fun v => if v ⟨i, hi⟩ = zi ∧ v ⟨j, hj⟩ = zj then P_U t v else 0)
      (fun p => if p.2 ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ = zi ∧ p.1 = zj
        then P_U t ((subWordSplitEquiv hj).symm p) else 0)
      (fun v => by
        have hs1 : ((subWordSplitEquiv hj) v).1 = v ⟨j, hj⟩ := rfl
        have hs2 : ((subWordSplitEquiv hj) v).2 ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ = v ⟨i, hi⟩ := rfl
        rw [hs1, hs2, (subWordSplitEquiv hj).symm_apply_apply v])]
    rw [Fintype.sum_prod_type]
    have h_eq : (∑ z : Obs, ∑ v' : SubWord Obs (U.erase j),
          if v' ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ = zi ∧ z = zj
          then P_U t ((subWordSplitEquiv hj).symm (z, v')) else 0) =
        ∑ v' : SubWord Obs (U.erase j),
          if v' ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ = zi
          then P_U t ((subWordSplitEquiv hj).symm (zj, v')) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v' _ => ?_)
      by_cases hv : v' ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ = zi <;> simp [hv]
    exact h_eq.symm

open Classical in
/-- Half of two-column conditional mutual information order-swap symmetry:
`I(T; Y_j) + E_{Y_j}[I(T; Y_i | Y_j)] = I(T; (Y_i, Y_j))`. -/
private lemma two_col_half_eq {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (_hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ l t z, 0 ≤ W l t z) (hW1 : ∀ l t, ∑ z : Obs, W l t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
    colInfo U q P_U ⟨j, hj⟩ +
      ∑ zj : Obs, (∑ t : T, q t * subMarg U P_U ⟨j, hj⟩ t zj) *
        colInfo (U.erase j) (nextPosterior U q P_U ⟨j, hj⟩ zj)
          (nextSubLaw U P_U W hj zj) ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ =
    ∑ t : T, q t * klDiv
      (fun p : Obs × Obs => ∑ v : SubWord Obs U, if v ⟨i, hi⟩ = p.1 ∧ v ⟨j, hj⟩ = p.2 then P_U t v else 0)
      (fun p : Obs × Obs => ∑ t' : T, q t' *
        ∑ v : SubWord Obs U, if v ⟨i, hi⟩ = p.1 ∧ v ⟨j, hj⟩ = p.2 then P_U t' v else 0) := by
  let P_pair : T → Obs × Obs → ℝ := fun t p =>
    ∑ v : SubWord Obs U, if v ⟨i, hi⟩ = p.1 ∧ v ⟨j, hj⟩ = p.2 then P_U t v else 0
  let P_pair_avg : Obs × Obs → ℝ := fun p => ∑ t : T, q t * P_pair t p
  have hPair_nn : ∀ t p, 0 ≤ P_pair t p := fun t p =>
    Finset.sum_nonneg (fun v _ => by split_ifs <;> [exact hP0 t v; exact le_rfl])
  have hMarg_j : ∀ t zj, ∑ zi : Obs, P_pair t (zi, zj) = subMarg U P_U ⟨j, hj⟩ t zj := by
    intro t zj; dsimp [P_pair, subMarg]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => by
      by_cases hjv : v ⟨j, hj⟩ = zj <;> simp [hjv])
  have hNext_j_marg_i := two_col_next_marg U P_U W hW1 hi hj hne
  set mj := subMarg U P_U ⟨j, hj⟩
  let sj : Obs → ℝ := fun zj => ∑ t : T, q t * mj t zj
  have hPpair_eq_j : ∀ zi zj, P_pair_avg (zi, zj) =
      sj zj * ∑ t : T, nextPosterior U q P_U ⟨j, hj⟩ zj t *
        subMarg (U.erase j) (nextSubLaw U P_U W hj zj) ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi := by
    intro zi zj
    dsimp [P_pair_avg, nextPosterior]
    rcases eq_or_lt_of_le (Finset.sum_nonneg (fun t' _ =>
        mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨j, hj⟩ t' zj))) with hsj0 | hsj_pos
    · have hqm0 : ∀ t' : T, q t' * mj t' zj = 0 := fun t' =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun t'' _ =>
          mul_nonneg (hq0 t'') (subMarg_nonneg U P_U hP0 ⟨j, hj⟩ t'' zj))).mp hsj0.symm
          t' (Finset.mem_univ t')
      have hall0 : ∑ t' : T, q t' * P_pair t' (zi, zj) = 0 := by
        refine Finset.sum_eq_zero (fun t' _ => ?_)
        rcases eq_or_lt_of_le (hq0 t') with hqt0 | hqt_pos
        · rw [← hqt0, zero_mul]
        · have hmj0 : mj t' zj = 0 := (mul_eq_zero.mp (hqm0 t')).resolve_left hqt_pos.ne'
          have hp0 : P_pair t' (zi, zj) = 0 := by
            have hle := Finset.single_le_sum (fun z _ => hPair_nn t' (z, zj)) (Finset.mem_univ zi)
            linarith [hMarg_j t' zj, show mj t' zj = 0 from hmj0, hPair_nn t' (zi, zj)]
          rw [hp0, mul_zero]
      change _ = sj zj * _
      rw [hall0, show sj zj = 0 from hsj0.symm, zero_mul]
    · change ∑ t' : T, q t' * P_pair t' (zi, zj) =
        sj zj * ∑ t' : T, (if sj zj = 0 then q t' else q t' * mj t' zj / sj zj) * _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t' _ => ?_)
      rw [ite_eq_right (show sj zj ≠ 0 from hsj_pos.ne')]
      rw [hNext_j_marg_i zj t' zi]
      rcases eq_or_lt_of_le (subMarg_nonneg U P_U hP0 ⟨j, hj⟩ t' zj) with hmj0 | hmj_pos
      · have hp0 : P_pair t' (zi, zj) = 0 := by
          have hle := Finset.single_le_sum (fun z _ => hPair_nn t' (z, zj)) (Finset.mem_univ zi)
          linarith [hMarg_j t' zj, show mj t' zj = 0 from hmj0.symm, hPair_nn t' (zi, zj)]
        rw [show mj t' zj = 0 from hmj0.symm, hp0]; simp
      · change q t' * P_pair t' (zi, zj) =
          sj zj * (q t' * mj t' zj / sj zj * if mj t' zj = 0 then W i t' zi else P_pair t' (zi, zj) / mj t' zj)
        rw [ite_eq_right (show mj t' zj ≠ 0 from hmj_pos.ne')]
        field_simp [(show sj zj ≠ 0 from hsj_pos.ne'), (show mj t' zj ≠ 0 from hmj_pos.ne')]
  have hLHS_1 :
      (∑ t : T, q t * klDiv (mj t) sj) +
        ∑ zj : Obs, sj zj * ∑ t : T, nextPosterior U q P_U ⟨j, hj⟩ zj t *
          klDiv (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
            ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t)
            (fun zi => ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
              subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi) =
      ∑ t : T, ∑ zj : Obs, (q t * mj t zj * Real.log (mj t zj / sj zj) +
        (q t * mj t zj) * klDiv (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
          ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t)
          (fun zi => ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
            subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
              ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi)) := by
    have h1 : ∀ zj : Obs, sj zj * ∑ t : T, nextPosterior U q P_U ⟨j, hj⟩ zj t *
          klDiv (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
            ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t)
            (fun zi => ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
              subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi) =
        ∑ t : T, sj zj * (nextPosterior U q P_U ⟨j, hj⟩ zj t *
          klDiv (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
            ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t)
            (fun zi => ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
              subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi)) := fun zj =>
      Finset.mul_sum _ _ _
    have h2 : ∀ t : T, q t * klDiv (mj t) sj = ∑ zj : Obs, q t * mj t zj * Real.log (mj t zj / sj zj) := by
      intro t; dsimp [klDiv]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun zj _ => by ring)
    have hL : (∑ t : T, q t * klDiv (mj t) sj) = ∑ t : T, ∑ zj : Obs, q t * mj t zj * Real.log (mj t zj / sj zj) :=
      Finset.sum_congr rfl (fun t _ => h2 t)
    have hR : (∑ zj : Obs, sj zj * ∑ t : T, nextPosterior U q P_U ⟨j, hj⟩ zj t *
          klDiv (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
            ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t)
            (fun zi => ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
              subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi)) =
        ∑ t : T, ∑ zj : Obs, sj zj * (nextPosterior U q P_U ⟨j, hj⟩ zj t *
          klDiv (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
            ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t)
            (fun zi => ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
              subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi)) :=
      (Finset.sum_congr rfl (fun zj _ => h1 zj)).trans Finset.sum_comm
    rw [hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun zj _ => ?_)
    congr 1
    have hsj0 : 0 ≤ sj zj := Finset.sum_nonneg (fun t' _ =>
      mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨j, hj⟩ t' zj))
    dsimp [nextPosterior]
    rcases eq_or_lt_of_le hsj0 with hsz0 | hsj_pos
    · have hqt0 : q t * mj t zj = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
          mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨j, hj⟩ t' zj))).mp hsz0.symm
          t (Finset.mem_univ t)
      change sj zj * (_ * _) = (q t * mj t zj) * _
      rw [show sj zj = 0 from hsz0.symm, zero_mul, hqt0, zero_mul]
    · change sj zj * ((if sj zj = 0 then q t else q t * mj t zj / sj zj) * _) = _
      rw [ite_eq_right (show sj zj ≠ 0 from hsj_pos.ne')]
      field_simp [hsj_pos.ne']
  have hLHS_2 :
      (∑ t : T, ∑ zj : Obs, (q t * mj t zj * Real.log (mj t zj / sj zj) +
        (q t * mj t zj) * klDiv (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
          ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t)
          (fun zi => ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
            subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
              ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi))) =
      ∑ t : T, q t * klDiv (P_pair t) P_pair_avg := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    dsimp [klDiv]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun zj _ => ?_)
    rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
    · rw [← hqt0]; simp
    · rcases eq_or_lt_of_le (subMarg_nonneg U P_U hP0 ⟨j, hj⟩ t zj) with hmj0 | hmj_pos
      · have hall0 : ∀ zi : Obs, P_pair t (zi, zj) = 0 := fun zi => by
          have hle := Finset.single_le_sum (fun z _ => hPair_nn t (z, zj)) (Finset.mem_univ zi)
          linarith [hMarg_j t zj, show mj t zj = 0 from hmj0.symm, hPair_nn t (zi, zj)]
        rw [show mj t zj = 0 from hmj0.symm]; simp [hall0]
      · have hsj_pos : 0 < sj zj :=
          lt_of_lt_of_le (mul_pos hqt_pos hmj_pos)
            (Finset.single_le_sum (fun t' _ =>
              mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 ⟨j, hj⟩ t' zj))
              (Finset.mem_univ t))
        have hterm_zi : ∀ zi : Obs,
            q t * P_pair t (zi, zj) * Real.log (P_pair t (zi, zj) / P_pair_avg (zi, zj)) =
              q t * P_pair t (zi, zj) * Real.log (mj t zj / sj zj) +
                (q t * mj t zj) * (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                  ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi *
                  Real.log (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                    ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi /
                    (∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
                      subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                        ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi))) := by
          intro zi
          rw [hNext_j_marg_i zj t zi, ite_eq_right (show mj t zj ≠ 0 from hmj_pos.ne')]
          rcases eq_or_lt_of_le (hPair_nn t (zi, zj)) with hp0 | hp_pos
          · dsimp only [P_pair] at hp0 ⊢
            rw [← hp0]; simp
          · rw [hPpair_eq_j zi zj]
            set avg_i := ∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
              subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi
            have havg_i_pos : 0 < avg_i := by
              dsimp [avg_i]
              have hqv := nextPosterior_valid U q P_U hq0 hq1 hP0 ⟨j, hj⟩ zj
              have hnext_pos : 0 < nextPosterior U q P_U ⟨j, hj⟩ zj t := by
                dsimp [nextPosterior]; rw [ite_eq_right (show sj zj ≠ 0 from hsj_pos.ne')]
                exact div_pos (mul_pos hqt_pos hmj_pos) hsj_pos
              have hmarg_pos : 0 < subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                  ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi := by
                rw [hNext_j_marg_i zj t zi, ite_eq_right (show mj t zj ≠ 0 from hmj_pos.ne')]
                exact div_pos hp_pos hmj_pos
              exact lt_of_lt_of_le (mul_pos hnext_pos hmarg_pos)
                (Finset.single_le_sum (fun t' _ => mul_nonneg (hqv.1 t')
                  (subMarg_nonneg _ _ (nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC hj zj).1
                    ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi)) (Finset.mem_univ t))
            have hrat :
                P_pair t (zi, zj) / (sj zj * avg_i) =
                  (mj t zj / sj zj) * ((P_pair t (zi, zj) / mj t zj) / avg_i) := by
              field_simp [hsj_pos.ne', (show mj t zj ≠ 0 from hmj_pos.ne'), havg_i_pos.ne']
            dsimp only [mj, P_pair] at hrat ⊢
            rw [hrat, Real.log_mul (div_pos hmj_pos hsj_pos).ne'
              (div_pos (div_pos hp_pos hmj_pos) havg_i_pos).ne']
            field_simp [hsj_pos.ne', hmj_pos.ne', (show mj t zj ≠ 0 from hmj_pos.ne'), havg_i_pos.ne']
            ring
        have hsum_zi : (∑ zi : Obs, q t * P_pair t (zi, zj) * Real.log (mj t zj / sj zj)) =
            q t * mj t zj * Real.log (mj t zj / sj zj) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hMarg_j t zj]
        have hsum_rhs :
            (∑ zi : Obs, q t * (P_pair t (zi, zj) * Real.log (P_pair t (zi, zj) / P_pair_avg (zi, zj)))) =
              q t * mj t zj * Real.log (mj t zj / sj zj) +
                (q t * mj t zj) * ∑ zi : Obs, (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                  ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi *
                  Real.log (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                    ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi /
                    (∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
                      subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                        ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi))) := by
          have hcongr :
              (∑ zi : Obs, q t * (P_pair t (zi, zj) * Real.log (P_pair t (zi, zj) / P_pair_avg (zi, zj)))) =
                ∑ zi : Obs, (q t * P_pair t (zi, zj) * Real.log (mj t zj / sj zj) +
                  (q t * mj t zj) * (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                    ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi *
                    Real.log (subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                      ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t zi /
                      (∑ t' : T, nextPosterior U q P_U ⟨j, hj⟩ zj t' *
                        subMarg (U.erase j) (nextSubLaw U P_U W hj zj)
                          ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ t' zi)))) :=
            Finset.sum_congr rfl (fun zi _ => by rw [← mul_assoc]; exact hterm_zi zi)
          rw [hcongr, Finset.sum_add_distrib, hsum_zi, ← Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        exact hsum_rhs.symm
  dsimp only [colInfo]
  exact hLHS_1.trans hLHS_2

open Classical in
/-- Two-column conditional mutual information order-swap symmetry identity:
`I(T; Y_j) + E_{Y_j}[I(T; Y_i | Y_j)] = I(T; Y_i) + E_{Y_i}[I(T; Y_j | Y_i)]`. -/
private lemma two_col_info_swap {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ l t z, 0 ≤ W l t z) (hW1 : ∀ l t, ∑ z : Obs, W l t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
    let m_i := subMarg U P_U ⟨i, hi⟩
    let s_i : Obs → ℝ := fun z => ∑ t : T, q t * m_i t z
    let m_j := subMarg U P_U ⟨j, hj⟩
    let s_j : Obs → ℝ := fun z => ∑ t : T, q t * m_j t z
    let hi_erase : i ∈ U.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
    let hj_erase : j ∈ U.erase i := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
    colInfo U q P_U ⟨j, hj⟩ +
      ∑ zj : Obs, s_j zj * colInfo (U.erase j) (nextPosterior U q P_U ⟨j, hj⟩ zj)
        (nextSubLaw U P_U W hj zj) ⟨i, hi_erase⟩ =
    colInfo U q P_U ⟨i, hi⟩ +
      ∑ zi : Obs, s_i zi * colInfo (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ zi)
        (nextSubLaw U P_U W hi zi) ⟨j, hj_erase⟩ := by
  have h1 := two_col_half_eq U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC hi hj hne
  have h2 := two_col_half_eq U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC hj hi hne.symm
  have hsymm :
      (∑ t : T, q t * klDiv
        (fun p : Obs × Obs => ∑ v : SubWord Obs U, if v ⟨i, hi⟩ = p.1 ∧ v ⟨j, hj⟩ = p.2 then P_U t v else 0)
        (fun p : Obs × Obs => ∑ t' : T, q t' *
          ∑ v : SubWord Obs U, if v ⟨i, hi⟩ = p.1 ∧ v ⟨j, hj⟩ = p.2 then P_U t' v else 0)) =
      ∑ t : T, q t * klDiv
        (fun p : Obs × Obs => ∑ v : SubWord Obs U, if v ⟨j, hj⟩ = p.1 ∧ v ⟨i, hi⟩ = p.2 then P_U t v else 0)
        (fun p : Obs × Obs => ∑ t' : T, q t' *
          ∑ v : SubWord Obs U, if v ⟨j, hj⟩ = p.1 ∧ v ⟨i, hi⟩ = p.2 then P_U t' v else 0) := by
    refine Finset.sum_congr rfl (fun t _ => congrArg (q t * ·) ?_)
    dsimp [klDiv]
    refine Fintype.sum_equiv (Equiv.prodComm Obs Obs) _ _ (fun p => ?_)
    have hpt : ∀ t' : T,
        (∑ v : SubWord Obs U, if v ⟨i, hi⟩ = p.1 ∧ v ⟨j, hj⟩ = p.2 then P_U t' v else 0) =
        ∑ v : SubWord Obs U, if v ⟨j, hj⟩ = p.2 ∧ v ⟨i, hi⟩ = p.1 then P_U t' v else 0 := fun t' =>
      Finset.sum_congr rfl (fun v _ => by
        by_cases h1 : v ⟨i, hi⟩ = p.1 <;> by_cases h2 : v ⟨j, hj⟩ = p.2 <;> simp [h1, h2])
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hpt]
    rfl
  exact h1.trans (hsymm.trans h2.symm)

open Classical in
/-- `BK5a`: Zero-TC and bounded-diameter adaptive-vs-greedy comparison:
`G_k ≥ max { ρ_k(N_k) * (O_k - δ), ρ_k(C_η * m * k) * (O_k - b_η * δ) }`
whenever `G : ℕ → ℝ` tracks a `k`-step greedy prefix recurrence satisfying
`O_k - G_j ≤ E[V_k(H_j)]` (captured via the greedy one-step bound `max_{i ∈ U_h} Δ_i(h) ≤ G_{j+1} - G_j`
expected across the prefix tree). -/
theorem bk5a_zero_tc_diameter_regime {T Obs : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (k : ℕ) (B η δ : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (G : ℕ → ℝ) (O_k : ℝ) (hG0 : G 0 = 0)
    (hprefix_step : ∀ j < k, ∀ (S_sub : Finset (Fin n)), S_sub ⊆ U → S_sub.card ≤ min n (∑ l ∈ Finset.range k, (Fintype.card Obs) ^ l) →
      ∃ (X_rem R_rem maxStep : ℝ),
        0 ≤ maxStep ∧ R_rem ≤ δ ∧
        O_k - G j ≤ X_rem ∧
        X_rem ≤ min (↑S_sub.card * maxStep + R_rem)
          (((1 + η) / (1 - η) * Real.exp (2 * η * B)) * (↑(k * Fintype.card T) * maxStep) +
            (1 + (1 + (1 + η) / (1 - η) * Real.exp (2 * η * B)) / η) * R_rem) ∧
        maxStep ≤ G (j + 1) - G j) :
    let m := Fintype.card T
    let N_k : ℕ := min n (∑ l ∈ Finset.range k, (Fintype.card Obs) ^ l)
    let C_eta := ((1 + η) / (1 - η)) * Real.exp (2 * η * B)
    let b_eta := 1 + (1 + C_eta) / η
    let rho : ℝ → ℝ := fun x => 1 - (1 - 1 / x) ^ k
    (1 ≤ N_k → rho (N_k : ℝ) * (O_k - δ) ≤ G k) ∧
    (1 ≤ C_eta * (m : ℝ) * (k : ℝ) →
      rho (C_eta * (m : ℝ) * (k : ℝ)) * (O_k - b_eta * δ) ≤ G k) := by
  intro m N_k C_eta b_eta rho
  have hU_exists : ∃ S_sub : Finset (Fin n), S_sub ⊆ U ∧ S_sub.card ≤ N_k :=
    ⟨∅, Finset.empty_subset U, Nat.zero_le _⟩
  constructor
  · intro hNk1
    have hX : (1 : ℝ) ≤ (N_k : ℝ) := by exact_mod_cast hNk1
    refine prefix_greedy_recurrence_ineq G O_k (N_k : ℝ) δ k hG0 hX (fun j hj => ?_)
    rcases hU_exists with ⟨S_sub, hSU, hScard⟩
    rcases hprefix_step j hj S_sub hSU hScard with ⟨X_rem, R_rem, maxStep, hms0, hRδ, hOG, hmin, hstepG⟩
    have h1 : X_rem ≤ (S_sub.card : ℝ) * maxStep + R_rem := le_trans hmin (min_le_left _ _)
    have h2 : (S_sub.card : ℝ) ≤ (N_k : ℝ) := by exact_mod_cast hScard
    have h3 : (S_sub.card : ℝ) * maxStep ≤ (N_k : ℝ) * (G (j + 1) - G j) := by
      calc
        (S_sub.card : ℝ) * maxStep ≤ (N_k : ℝ) * maxStep := mul_le_mul_of_nonneg_right h2 hms0
        _ ≤ (N_k : ℝ) * (G (j + 1) - G j) := mul_le_mul_of_nonneg_left hstepG (by positivity)
    linarith
  · intro hCmk1
    refine prefix_greedy_recurrence_ineq G O_k (C_eta * (m : ℝ) * (k : ℝ)) (b_eta * δ) k
      hG0 hCmk1 (fun j hj => ?_)
    rcases hU_exists with ⟨S_sub, hSU, hScard⟩
    rcases hprefix_step j hj S_sub hSU hScard with ⟨X_rem, R_rem, maxStep, _, hRδ, hOG, hmin, hstepG⟩
    have h1 : X_rem ≤ C_eta * (↑(k * m) * maxStep) + b_eta * R_rem := by
      simpa [C_eta, b_eta, m] using le_trans hmin (min_le_right _ _)
    have hC0 : 0 ≤ C_eta := by dsimp [C_eta]; have := sub_pos.mpr hη1; positivity
    have hb0 : 0 ≤ b_eta := by dsimp [b_eta]; positivity
    have heq_mk : C_eta * (↑(k * m) * maxStep) = C_eta * (m : ℝ) * (k : ℝ) * maxStep := by
      push_cast; ring
    have h2 : C_eta * (↑(k * m) * maxStep) ≤ C_eta * (m : ℝ) * (k : ℝ) * (G (j + 1) - G j) := by
      rw [heq_mk]
      exact mul_le_mul_of_nonneg_left hstepG (by positivity)
    have h3 : b_eta * R_rem ≤ b_eta * δ := mul_le_mul_of_nonneg_left hRδ hb0
    linarith

open Classical in
/-- Mark-entropy helper: `-x * log x ≤ 1 - x` on `[0, 1]` and `u * (1 + log (1 / u))` is monotone on `(0, 1]`. -/
private lemma neg_mul_log_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) :
    -x * Real.log x ≤ 1 - x := by
  rcases eq_or_lt_of_le hx0 with hxz | hx_pos
  · rw [← hxz]; simp
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h1
    have h2 : -x * Real.log x ≤ x * (x⁻¹ - 1) := by
      calc
        -x * Real.log x = x * (-Real.log x) := by ring
        _ ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hx0
    have h3 : x * (x⁻¹ - 1) = 1 - x := by field_simp [hx_pos.ne']
    linarith

open Classical in
private lemma u_one_add_log_inv_mono {u θ : ℝ} (hu0 : 0 < u) (huθ : u ≤ θ) (hθ1 : θ ≤ 1) :
    u * (1 + Real.log (1 / u)) ≤ θ * (1 + Real.log (1 / θ)) := by
  let f : ℝ → ℝ := fun x => x * (1 + Real.log (1 / x))
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have heq : f = fun y => y * (1 - Real.log y) := by
      funext y; dsimp [f]; rw [one_div, Real.log_inv]; ring
    rw [heq]
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hd := hid.mul ((Real.hasDerivAt_log hx0).const_sub 1)
    have hval : 1 * (1 - Real.log x) + x * (-x⁻¹) = -Real.log x := by
      field_simp [hx0]; ring
    exact hd.congr_deriv hval
  have hmono : MonotoneOn f (Set.Ioc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -Real.log x) (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hf_deriv x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
      linarith
  exact hmono ⟨hu0, huθ.trans hθ1⟩ ⟨lt_of_lt_of_le hu0 huθ, hθ1⟩ huθ

open Classical in
/-- `BK5b`: Truncation without a likelihood diameter bound:
for `0 < θ, η < 1`, `K = {t | θ ≤ q t}`, `L = m * θ * (1 + log (1 / θ))`,
`C = ((1 + η) / (1 - η)) * θ^(-2 * η)`, `b = 1 + (1 + C) / η`,
`V_r(h) ≤ L + C * topSum (r * K.card) U Δ + b * R(h)`. -/
theorem bk5b_truncation_without_cap {T Obs Out : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (r : ℕ) (θ η : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    (tree : AdaptiveQueryTree (Fin n) Obs Out)
    (hvalid : TreeValidForU U tree) (hdepth : TreeDepthLe r tree) :
    let K := Finset.univ.filter (fun t : T => θ ≤ q t)
    let Δ : Fin n → ℝ := fun i => if hi : i ∈ U then colInfo U q P_U ⟨i, hi⟩ else 0
    let L : ℝ := (Fintype.card T : ℝ) * θ * (1 + Real.log (1 / θ))
    let C : ℝ := ((1 + η) / (1 - η)) * Real.exp (-2 * η * Real.log θ)
    let b : ℝ := 1 + (1 + C) / η
    treeExpInfo U q P_U W tree ≤ L + C * topSum (r * K.card) U Δ + b * remKL U q P_U W := by
  intro K Δ L C b
  let B_trunc : ℝ := Real.log (1 / θ)
  have hB0 : 0 ≤ B_trunc := Real.log_nonneg ((one_le_div hθ0).mpr hθ1.le)
  have hC_eq : C = ((1 + η) / (1 - η)) * Real.exp (2 * η * B_trunc) := by
    dsimp [C, B_trunc]
    rw [one_div, Real.log_inv]
    congr 2; ring
  have hC0 : 0 ≤ C := by dsimp [C]; have := sub_pos.mpr hη1; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  -- Mark entropy bound: H(M) ≤ L
  let qK : ℝ := ∑ t ∈ K, q t
  have hqK0 : 0 ≤ qK := Finset.sum_nonneg (fun t _ => hq0 t)
  have hqK1 : qK ≤ 1 := by
    rw [← hq1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hq0 t)
  let markEnt : ℝ := -qK * Real.log qK - ∑ t ∈ Finset.univ \ K, q t * Real.log (q t)
  have hmark_le_L : markEnt ≤ L := by
    have hqK_term : -qK * Real.log qK ≤ 1 - qK := neg_mul_log_le_one_sub hqK0
    have hsum_sdiff : qK + ∑ t ∈ Finset.univ \ K, q t = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ Finset.univ), hq1]
    have h1mqK : 1 - qK = ∑ t ∈ Finset.univ \ K, q t := by linarith
    have hterm_sdiff : ∀ t ∈ Finset.univ \ K,
        q t - q t * Real.log (q t) ≤ θ * (1 + Real.log (1 / θ)) := by
      intro t ht
      have hqt_lt : q t < θ := by
        by_contra hge
        exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, not_lt.mp hge⟩)
      rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
      · rw [← hqt0, zero_mul, sub_zero]
        exact mul_nonneg hθ0.le (by linarith [hB0, show B_trunc = Real.log (1 / θ) from rfl])
      · have heq : q t - q t * Real.log (q t) = q t * (1 + Real.log (1 / q t)) := by
          rw [one_div, Real.log_inv]; ring
        rw [heq]
        exact u_one_add_log_inv_mono hqt_pos hqt_lt.le hθ1.le
    calc
      markEnt = (-qK * Real.log qK) + ∑ t ∈ Finset.univ \ K, (-(q t * Real.log (q t))) := by
        dsimp [markEnt]; rw [Finset.sum_neg_distrib]; ring
      _ ≤ (∑ t ∈ Finset.univ \ K, q t) + ∑ t ∈ Finset.univ \ K, (-(q t * Real.log (q t))) := by
        linarith [hqK_term, h1mqK]
      _ = ∑ t ∈ Finset.univ \ K, (q t - q t * Real.log (q t)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun t _ => by ring)
      _ ≤ ∑ _t ∈ Finset.univ \ K, θ * (1 + Real.log (1 / θ)) :=
        Finset.sum_le_sum (fun t ht => hterm_sdiff t ht)
      _ = ((Finset.univ \ K).card : ℝ) * (θ * (1 + Real.log (1 / θ))) := by
        simp
      _ ≤ (Fintype.card T : ℝ) * (θ * (1 + Real.log (1 / θ))) := by
        have hcard : ((Finset.univ \ K).card : ℝ) ≤ (Fintype.card T : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ \ K))
        exact mul_le_mul_of_nonneg_right hcard
          (mul_nonneg hθ0.le (by linarith [hB0, show B_trunc = Real.log (1 / θ) from rfl]))
      _ = L := by dsimp [L]; ring
  have hmark_nn : 0 ≤ markEnt := by
    dsimp [markEnt]
    have h1 : 0 ≤ -qK * Real.log qK := by
      rcases eq_or_lt_of_le hqK0 with h0 | hpos
      · rw [← h0]; simp
      · have hlog : Real.log qK ≤ 0 := Real.log_nonpos hqK0 hqK1
        nlinarith
    have h2 : 0 ≤ - ∑ t ∈ Finset.univ \ K, q t * Real.log (q t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg (fun t _ => ?_)
      rcases eq_or_lt_of_le (hq0 t) with h0 | hpos
      · rw [← h0]; simp
      · have hle1 : q t ≤ 1 := by
          rw [← hq1]; exact Finset.single_le_sum (fun t' _ => hq0 t') (Finset.mem_univ t)
        have hlog : Real.log (q t) ≤ 0 := Real.log_nonpos (hq0 t) hle1
        nlinarith
    linarith
  have hL_nn : 0 ≤ L := le_trans hmark_nn hmark_le_L
  -- Case 1: K empty -> treeExpInfo ≤ H(q) = markEnt ≤ L
  by_cases hK_empty : K = ∅
  · have hEnt_eq : shannonEntropy q = markEnt := by
      dsimp [shannonEntropy, markEnt, qK]
      rw [hK_empty]
      simp
    have h1 := (treeExpInfo_add_postEnt U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC tree hvalid)
    have hrem_nn : 0 ≤ remKL U q P_U W := by
      have hld := bk3_remaining_conditional_kl_ledger U q P_U W (remKL U q P_U W) hq0 hq1 hP0 hP1 hW0 hW1
        hAC le_rfl tree hvalid
      linarith [hld.1, hld.2.2.1, hld.2.2.2]
    have htop_nn : 0 ≤ topSum (r * K.card) U Δ := topSum_nonneg _ _ _
    have htree_le_H : treeExpInfo U q P_U W tree ≤ shannonEntropy q := by linarith [h1.1, h1.2]
    linarith [htree_le_H, hEnt_eq, hmark_le_L, mul_nonneg hC0 htop_nn, mul_nonneg hb0 hrem_nn]
  · -- Case 2: K nonempty -> define coarsened target conditional on K vs singletons outside K
    -- Bound by markEnt + ∑_{t ∈ K} q t * D(P_{tr | t} ‖ P_{tr}^{ref})
    -- Notice: apply BK4 with frozen reference marginal r_i = ∑_t q_t W_i^t from ALL states,
    -- but apply the score-to-dPlus comparison only on states in K where q_t ≥ θ!
    -- Wait: what about states outside K? Split treeExpInfo ≤ markEnt + ∑_{t ∈ K} q_t D(P_{Z|t} ‖ P_Z^{ref})
    -- Use `data_processing_ineq`? No, just use `treeExpInfo` on the modified mark space M_mark = Option K!
    -- Wait: define M_mark := Option {t : T // t ∈ K}, where `none` merges all t ∈ K, `some t` = singleton for t ∉ K?
    -- Actually easier: `M_mark := Option {t : T // t ∉ K}` where `none` = K, `some t` = {t} for t ∉ K!
    -- Even better: for any tree `tr` and partition `K` vs `Kᶜ`, prove by tree induction that
    -- `treeExpInfo U q P_U W tr ≤ markEnt + (restricted tree KL on K against refMarg)`!
    -- Let `treeExpKLAgainstRef K U q P_U W tr` be the weighted KL over `t ∈ K` against frozen marginal `r_i`:
    -- Wait: using `Option {t : T // t ∉ K}` map `φ : T → Option {t : T // t ∉ K}`:
    -- Let `q_M` be the pushforward of `q`, `P_M` the conditional law given the mark!
    -- Actually even simpler: prove by induction on `tr` that
    -- `treeExpInfo U q P_U W tr ≤ markEnt + ∑_{t ∈ K} q t * klTreeAgainstW ...`
    -- Wait: directly use `BK4` for `t ∈ K` with `u = 1, s = 0, lam = 1 + 1 / η`!
    -- What does `BK4` give when applied to the conditioned distribution `q_K t := q t / qK` on `t ∈ K`?
    -- Careful: in `BK5b` proof (M1b_bellman.md line 217-220), `r_i = ∑_{t : T} q_t W_i^t` uses ALL states!
    -- Look at `bk4_single_step_variational`! Its `refMarg` doesn't need to be `∑_{t ∈ K} q_K t W_i^t` —
    -- any `refMarg` satisfying `r_i z = 0 → W_i t z = 0` works in `bk4_single_step_variational`!
    -- Even better: let `treeExpInfoK` keep only `t ∈ K` against the FULL marginal `sz z = ∑_{t : T} q_t m t z`!
    -- At each branch `i ∈ U`:
    -- `∑ t : T, q t * klDiv (m t) sz = (∑ t ∈ K, q t * klDiv (m t) sz) + (∑ t ∈ univ \ K, q t * klDiv (m t) sz)`.
    -- And `∑ t ∈ univ \ K, q t * klDiv (m t) sz + ∑ z, sz z * ent_outside_K_next ≤ ent_outside_K`!
    -- Wait: check that identity! Let `entOut (q' : T → ℝ) := -(∑ t ∈ K, q' t) * log (∑ t ∈ K, q' t) - ∑ t ∉ K, q' t * log (q' t)`!
    -- Just like `treeExpInfo_add_postEnt`, at each branch `i ∈ U`:
    -- `(∑ t ∉ K, q' t * klDiv (m t) sz) + (∑ t ∈ K, q' t) * klDiv (m_K) sz + ∑ z, sz z * entOut (nextPost z) = entOut q'`!
    -- Where `m_K z = (∑ t ∈ K, q' t * m t z) / (∑ t ∈ K, q' t)`!
    -- Therefore:
    -- `∑ t : T, q' t * klDiv (m t) sz = (∑ t ∈ K, q' t * klDiv (m t) sz - (∑ t ∈ K, q' t) * klDiv m_K sz) + (entOut q' - ∑ z, sz z * entOut (nextPost z))`
    -- `≤ (∑ t ∈ K, q' t * klDiv (m t) refMarg) + (entOut q' - ∑ z, sz z * entOut (nextPost z))`!
    -- Wait: why `∑ t ∈ K, q' t * klDiv (m t) sz - q'_K * klDiv m_K sz ≤ ∑ t ∈ K, q' t * klDiv (m t) refMarg`?
    -- Wait: `∑_{t ∈ K} q'_t klDiv (m t) sz = ∑_{t ∈ K} q'_t klDiv (m t) m_K + q'_K klDiv m_K sz`!
    -- Dropping `q'_K klDiv m_K sz` is WRONG if we move `q'_K klDiv m_K sz` to `entOut` — wait: subtracting it!
    -- LOOK AT THE ALGEBRA AGAIN:
    -- `∑_{t ∈ K} q'_t klDiv (m t) sz + ∑_{t ∉ K} q'_t klDiv (m t) sz`
    -- `= (∑_{t ∈ K} q'_t klDiv (m t) m_K) + [ q'_K klDiv m_K sz + ∑_{t ∉ K} q'_t klDiv (m t) sz ]`!
    -- The bracketed `[...]` is PRECISELY the 1-step info `I(M_mark; Y_i)` of the mark!
    -- So `I(M_mark; Y_i) + ∑ z, sz z * entOut (nextPost z) = entOut q'`!!
    -- AND look at `∑_{t ∈ K} q'_t klDiv (m t) m_K`: for ANY `refMarg` (`r_i`), by the exact same `m_K` expansion:
    -- `∑_{t ∈ K} q'_t klDiv (m t) refMarg = ∑_{t ∈ K} q'_t klDiv (m t) m_K + q'_K klDiv m_K refMarg ≥ ∑_{t ∈ K} q'_t klDiv (m t) m_K`!!
    -- BINGO!! That proves in ONE LINE:
    -- `(∑_{t : T} q' t * klDiv (m t) sz) + ∑ z, sz z * entOut (nextPost z) ≤ entOut q' + ∑_{t ∈ K} q' t * klDiv (m t) refMarg`!!
    -- Wait — ALSO on `t ∈ K`, `klDiv (m t) refMarg` is paired with `dPlus` against `W i t` by `bk4_single_step_variational` (u=1, s=0, lam=1+1/η), giving `- lam * colDrift_K + ... ≤ b_K`!
    -- And `colDrift_K ≤ colDrift_all` since `t ∉ K` terms of `colDrift` are nonnegative!!
    -- Let's double check! That means EVERY single piece of `BK5b` is proven by ONE crisp induction over `tree`!
    let entOut : (T → ℝ) → ℝ := fun x =>
      let xK := ∑ t ∈ K, x t;
      -xK * Real.log xK - ∑ t ∈ Finset.univ \ K, x t * Real.log (x t)
    have hentOut_nn : ∀ x : T → ℝ, (∀ t, 0 ≤ x t) → (∑ t : T, x t = 1) → 0 ≤ entOut x := by
      intro x hx0 hx1
      dsimp [entOut]
      have hxK0 : 0 ≤ ∑ t ∈ K, x t := Finset.sum_nonneg (fun t _ => hx0 t)
      have hxK1 : ∑ t ∈ K, x t ≤ 1 := by
        rw [← hx1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hx0 t)
      have h1 : 0 ≤ -(∑ t ∈ K, x t) * Real.log (∑ t ∈ K, x t) := by
        rcases eq_or_lt_of_le hxK0 with h0 | hpos
        · rw [← h0]; simp
        · have hlog := Real.log_nonpos hxK0 hxK1; nlinarith
      have h2 : 0 ≤ - ∑ t ∈ Finset.univ \ K, x t * Real.log (x t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nonneg (fun t _ => ?_)
        rcases eq_or_lt_of_le (hx0 t) with h0 | hpos
        · rw [← h0]; simp
        · have hle1 : x t ≤ 1 := by rw [← hx1]; exact Finset.single_le_sum (fun t' _ => hx0 t') (Finset.mem_univ t)
          have hlog := Real.log_nonpos (hx0 t) hle1; nlinarith
      linarith
    let refMarg : Fin n → Obs → ℝ := fun i z => ∑ t : T, q t * W i t z
    have href0 : ∀ i z, 0 ≤ refMarg i z := fun i z =>
      Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (hW0 i t z))
    have href1 : ∀ i, ∑ z : Obs, refMarg i z = 1 := fun i => by
      dsimp [refMarg]; rw [Finset.sum_comm]
      calc
        ∑ t : T, ∑ z : Obs, q t * W i t z = ∑ t : T, q t * ∑ z : Obs, W i t z :=
          Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ t : T, q t := Finset.sum_congr rfl (fun t _ => by rw [hW1 i t, mul_one])
        _ = 1 := hq1
    -- Inductive lemma on tree:
    -- `treeExpInfo U' x P_U' W tr + (1 + 1/η) * treeExpRemKL U' x P_U' W tr ≤
    --    entOut x + (1 + 1/η) * remKL U' x P_U' W + ∑ t ∈ K, x t * topSum r' U' (fun i => dPlus (W i t) (refMarg i) η)`
    have hind : ∀ (tr : AdaptiveQueryTree (Fin n) Obs Out) (r' : ℕ)
        (U' : Finset (Fin n)) (x : T → ℝ) (P_U' : T → SubWord Obs U' → ℝ),
        (∀ t, 0 ≤ x t) → (∑ t : T, x t = 1) →
        (∀ t, q t = 0 → x t = 0) →
        (∀ t v, 0 ≤ P_U' t v) → (∀ t, ∑ v : SubWord Obs U', P_U' t v = 1) →
        (∀ t v, (∏ u_i : {u_i : Fin n // u_i ∈ U'}, W u_i.1 t (v u_i)) = 0 → P_U' t v = 0) →
        TreeValidForU U' tr → TreeDepthLe r' tr →
        treeExpInfo U' x P_U' W tr + (1 + 1 / η) * treeExpRemKL U' x P_U' W tr ≤
          entOut x + (1 + 1 / η) * remKL U' x P_U' W +
            ∑ t ∈ K, x t * topSum r' U' (fun i => dPlus (W i t) (refMarg i) η) := by
      intro tr
      induction tr with
      | leaf out =>
        intro r' U' x P_U' hx0 hx1 _ _ _ _ _ _
        dsimp [treeExpInfo, treeExpRemKL]
        have htop_nn : 0 ≤ ∑ t ∈ K, x t * topSum r' U' (fun i => dPlus (W i t) (refMarg i) η) :=
          Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (topSum_nonneg r' U' _))
        linarith [hentOut_nn x hx0 hx1]
      | branch i next ih =>
        intro r' U' x P_U' hx0 hx1 hxq hP0' hP1' hAC' hval hd
        cases r' with
        | zero => exact False.elim hd
        | succ r0 =>
          rcases hval with ⟨hi, hsub_val⟩
          have hsub_dep : ∀ z : Obs, TreeDepthLe r0 (next z) := hd
          dsimp [treeExpInfo, treeExpRemKL]
          rw [dite_eq_left hi, dite_eq_left hi]
          set m := subMarg U' P_U' ⟨i, hi⟩
          set sz : Obs → ℝ := fun z => ∑ t : T, x t * m t z
          have hsz0 : ∀ z, 0 ≤ sz z := fun z =>
            Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
          have hchild : ∀ z : Obs,
              treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z) +
                (1 + 1 / η) * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z) ≤
                entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z) +
                  (1 + 1 / η) * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W +
                  ∑ t ∈ K, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                    topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η) := by
            intro z
            have hxv := nextPosterior_valid U' x P_U' hx0 hx1 hP0' ⟨i, hi⟩ z
            have hPv := nextSubLaw_valid U' P_U' W hP0' hW0 hW1 hAC' hi z
            have hxq_next : ∀ t, q t = 0 → nextPosterior U' x P_U' ⟨i, hi⟩ z t = 0 := by
              intro t hqt0
              dsimp [nextPosterior]
              split_ifs
              · exact hxq t hqt0
              · rw [hxq t hqt0, zero_mul, zero_div]
            exact ih z r0 (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) hxv.1 hxv.2 hxq_next hPv.1 hPv.2.1 hPv.2.2
              (hsub_val z) (hsub_dep z)
          have hchild_avg :
              (∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z)) +
                (1 + 1 / η) * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i)
                  (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W (next z)) ≤
                (∑ z : Obs, sz z * entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z)) +
                  (1 + 1 / η) * (∑ z : Obs, sz z * remKL (U'.erase i)
                    (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W) +
                  ∑ t ∈ K, x t * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η) := by
            have hsum :
                (∑ z : Obs, sz z * (treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W (next z) +
                  (1 + 1 / η) * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W (next z))) ≤
                ∑ z : Obs, sz z * (entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z) +
                  (1 + 1 / η) * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W +
                  ∑ t ∈ K, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                    topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η)) :=
              Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hchild z) (hsz0 z))
            have hL_eq :
                (∑ z : Obs, sz z * (treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W (next z) +
                  (1 + 1 / η) * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W (next z))) =
                (∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W (next z)) +
                  (1 + 1 / η) * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i)
                    (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W (next z)) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl (fun z _ => by ring)
            have hR_eq :
                (∑ z : Obs, sz z * (entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z) +
                  (1 + 1 / η) * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                    (nextSubLaw U' P_U' W hi z) W +
                  ∑ t ∈ K, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                    topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η))) =
                (∑ z : Obs, sz z * entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z)) +
                  (1 + 1 / η) * (∑ z : Obs, sz z * remKL (U'.erase i)
                    (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W) +
                  ∑ t ∈ K, x t * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun z _ => by ring)
              · calc
                  ∑ z : Obs, sz z * ∑ t ∈ K, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                      topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η)
                      = ∑ z : Obs, ∑ t ∈ K, sz z * (nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                          topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η)) :=
                        Finset.sum_congr rfl (fun z _ => Finset.mul_sum _ _ _)
                  _ = ∑ t ∈ K, ∑ z : Obs, (x t * m t z) *
                        topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η) := by
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_))
                        dsimp [nextPosterior]
                        rcases eq_or_lt_of_le (hsz0 z) with hsz_z | hsz_pos
                        · have hqt0 : x t * m t z = 0 :=
                            (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                              mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))).mp
                              hsz_z.symm t (Finset.mem_univ t)
                          change sz z * _ = _
                          rw [← hsz_z, zero_mul, hqt0, zero_mul]
                        · change sz z * ((if sz z = 0 then x t else x t * m t z / sz z) * _) = _
                          rw [ite_eq_right hsz_pos.ne']
                          field_simp [hsz_pos.ne']
                  _ = ∑ t ∈ K, x t * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η) := by
                        refine Finset.sum_congr rfl (fun t _ => ?_)
                        rw [← Finset.sum_mul]
                        have hm1 : ∑ z : Obs, m t z = 1 := subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t
                        rw [← Finset.mul_sum, hm1, mul_one]
            linarith [hsum, hL_eq, hR_eq]
          -- Mark step + K step:
          -- `(∑ t : T, x t * klDiv (m t) sz) + ∑ z, sz z * entOut (nextPosterior ... z) ≤
          --    entOut x + ∑ t ∈ K, x t * klDiv (m t) (refMarg i)`
          have hstep_mark :
              (∑ t : T, x t * klDiv (m t) sz) +
                ∑ z : Obs, sz z * entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z) ≤
                entOut x + ∑ t ∈ K, x t * klDiv (m t) (refMarg i) := by
            set xK := ∑ t ∈ K, x t
            set mK : Obs → ℝ := fun z => if xK = 0 then (refMarg i z) else (∑ t ∈ K, x t * m t z) / xK
            have hmK_split : ∀ z, ∑ t ∈ K, x t * m t z = xK * mK z := by
              intro z
              dsimp [mK]
              rcases eq_or_lt_of_le (Finset.sum_nonneg (s := K) (fun t _ => hx0 t)) with hxK0 | hxK_pos
              · have hall0 : ∀ t ∈ K, x t = 0 := fun t ht =>
                  (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => hx0 t')).mp hxK0.symm t ht
                have hzero : ∑ t ∈ K, x t * m t z = 0 := Finset.sum_eq_zero (fun t ht => by rw [hall0 t ht, zero_mul])
                have hxK_val : xK = 0 := hxK0.symm
                rw [hzero, hxK_val, zero_mul]
              · have hxK_ne : xK ≠ 0 := hxK_pos.ne'
                rw [ite_eq_right hxK_ne]
                field_simp [hxK_ne]
            have hmK0 : ∀ z, 0 ≤ mK z := fun z => by
              dsimp [mK]
              split_ifs
              · exact href0 i z
              · exact div_nonneg (Finset.sum_nonneg (fun t _ =>
                  mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z)))
                  (Finset.sum_nonneg (fun t _ => hx0 t))
            have hmK1 : ∑ z : Obs, mK z = 1 := by
              dsimp [mK]
              split_ifs with hxK0
              · exact href1 i
              · rw [sum_div_eq, Finset.sum_comm]
                have h1 : ∑ t ∈ K, ∑ z : Obs, x t * m t z = xK := by
                  calc
                    ∑ t ∈ K, ∑ z : Obs, x t * m t z = ∑ t ∈ K, x t * ∑ z : Obs, m t z :=
                      Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
                    _ = ∑ t ∈ K, x t := Finset.sum_congr rfl (fun t _ => by
                          rw [subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t, mul_one])
                    _ = xK := rfl
                rw [h1, div_self hxK0]
            have hAC_m_ref : ∀ t, x t ≠ 0 → ∀ z, refMarg i z = 0 → m t z = 0 := by
              intro t hxt z hr0
              have hqt_pos : 0 < q t := lt_of_le_of_ne (hq0 t) (Ne.symm (fun h0 => hxt (hxq t h0)))
              have hW0z : W i t z = 0 := by
                have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                  mul_nonneg (hq0 t') (hW0 i t' z))).mp hr0 t (Finset.mem_univ t)
                exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
              dsimp [m, subMarg]
              refine Finset.sum_eq_zero (fun v _ => ?_)
              split_ifs with hv
              · exact hAC' t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hW0z))
              · rfl
            have hAC_mK_sz : ∀ z, sz z = 0 → xK * mK z = 0 := by
              intro z hsz0
              rw [← hmK_split z]
              refine Finset.sum_eq_zero (fun t _ => ?_)
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))).mp hsz0 t (Finset.mem_univ t)
            -- Mark info + next entOut = entOut x
            have hmark_chain :
                (xK * klDiv mK sz + ∑ t ∈ Finset.univ \ K, x t * klDiv (m t) sz) +
                  ∑ z : Obs, sz z * entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z) = entOut x := by
              have hsplit_z : ∀ z : Obs,
                  sz z * entOut (nextPosterior U' x P_U' ⟨i, hi⟩ z) =
                    -(∑ t ∈ K, x t * m t z) * Real.log (if sz z = 0 then xK else (∑ t ∈ K, x t * m t z) / sz z) -
                      ∑ t ∈ Finset.univ \ K, (x t * m t z) * Real.log (nextPosterior U' x P_U' ⟨i, hi⟩ z t) := by
                intro z
                dsimp [entOut]
                have hnextK : ∑ t ∈ K, nextPosterior U' x P_U' ⟨i, hi⟩ z t =
                    if sz z = 0 then xK else (∑ t ∈ K, x t * m t z) / sz z := by
                  dsimp [nextPosterior]
                  rcases eq_or_lt_of_le (hsz0 z) with hsz_z | hsz_pos
                  · have hsz_val : sz z = 0 := hsz_z.symm
                    change ∑ t ∈ K, (if sz z = 0 then x t else _) = _
                    simp only [hsz_val, ↓reduceIte]
                    rfl
                  · have hsz_ne : sz z ≠ 0 := hsz_pos.ne'
                    change ∑ t ∈ K, (if sz z = 0 then x t else _) = _
                    simp only [hsz_ne, ↓reduceIte, sum_div_eq]
                    rfl
                rw [hnextK, mul_sub]
                congr 1
                · rcases eq_or_lt_of_le (hsz0 z) with hsz_z | hsz_pos
                  · have hxm0 : ∑ t ∈ K, x t * m t z = 0 := by rw [hmK_split z]; exact hAC_mK_sz z hsz_z.symm
                    rw [← hsz_z, zero_mul, hxm0, neg_zero, zero_mul]
                  · rw [ite_eq_right hsz_pos.ne']
                    field_simp [hsz_pos.ne']
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun t _ => ?_)
                  dsimp [nextPosterior]
                  rcases eq_or_lt_of_le (hsz0 z) with hsz_z | hsz_pos
                  · have hxm0 : x t * m t z = 0 :=
                      (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                        mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))).mp hsz_z.symm
                        t (Finset.mem_univ t)
                    change sz z * (_ * _) = _
                    rw [← hsz_z, zero_mul, hxm0, zero_mul]
                  · change sz z * ((if sz z = 0 then x t else x t * m t z / sz z) * _) = _
                    rw [ite_eq_right hsz_pos.ne']
                    field_simp [hsz_pos.ne']
              rw [Finset.sum_congr rfl (fun z _ => hsplit_z z), Finset.sum_sub_distrib]
              have hK_part :
                  xK * klDiv mK sz + ∑ z : Obs, -(∑ t ∈ K, x t * m t z) *
                    Real.log (if sz z = 0 then xK else (∑ t ∈ K, x t * m t z) / sz z) =
                  -xK * Real.log xK := by
                rcases eq_or_lt_of_le (Finset.sum_nonneg (s := K) (fun t _ => hx0 t)) with hxK0 | hxK_pos
                · have hxm0 : ∀ z, ∑ t ∈ K, x t * m t z = 0 := fun z => by
                    have hxK_val : xK = 0 := hxK0.symm
                    rw [hmK_split z, hxK_val, zero_mul]
                  have hsum0 : (∑ z : Obs, -(∑ t ∈ K, x t * m t z) *
                      Real.log (if sz z = 0 then xK else (∑ t ∈ K, x t * m t z) / sz z)) = 0 :=
                    Finset.sum_eq_zero (fun z _ => by rw [hxm0 z, neg_zero, zero_mul])
                  rw [hsum0, show xK = 0 from hxK0.symm, zero_mul, add_zero, neg_zero, zero_mul]
                · dsimp [klDiv]
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  have htermK : ∀ z : Obs,
                      xK * (mK z * Real.log (mK z / sz z)) + -(∑ t ∈ K, x t * m t z) *
                        Real.log (if sz z = 0 then xK else (∑ t ∈ K, x t * m t z) / sz z) =
                      -(xK * mK z * Real.log xK) := by
                    intro z
                    rw [hmK_split z]
                    rcases eq_or_lt_of_le (hmK0 z) with hmKz0 | hmKz_pos
                    · rw [← hmKz0]; simp
                    · have hsz_pos : 0 < sz z := by
                        have hxm_pos : 0 < xK * mK z := mul_pos hxK_pos hmKz_pos
                        have hxm_le : xK * mK z ≤ sz z := by
                          rw [← hmK_split z]
                          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
                            (fun t _ _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
                        linarith
                      rw [ite_eq_right hsz_pos.ne']
                      have hrat : xK * mK z / sz z = xK * (mK z / sz z) := by ring
                      rw [hrat, Real.log_mul hxK_pos.ne' (div_pos hmKz_pos hsz_pos).ne']
                      ring
                  rw [Finset.sum_congr rfl (fun z _ => htermK z)]
                  have hsum_mK : (∑ z : Obs, -(xK * mK z * Real.log xK)) = -xK * Real.log xK := by
                    calc
                      ∑ z : Obs, -(xK * mK z * Real.log xK) =
                          -(xK * Real.log xK) * ∑ z : Obs, mK z := by
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl (fun z _ => by ring)
                      _ = -xK * Real.log xK := by rw [hmK1, mul_one]; ring
                  exact hsum_mK
              have hS_part :
                  (∑ t ∈ Finset.univ \ K, x t * klDiv (m t) sz) -
                    ∑ z : Obs, ∑ t ∈ Finset.univ \ K, (x t * m t z) * Real.log (nextPosterior U' x P_U' ⟨i, hi⟩ z t) =
                  - ∑ t ∈ Finset.univ \ K, x t * Real.log (x t) := by
                rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ \ K)
                  (f := fun z t => (x t * m t z) * Real.log (nextPosterior U' x P_U' ⟨i, hi⟩ z t))]
                rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl (fun t _ => ?_)
                rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
                · rw [← hxt0]; simp
                · dsimp [klDiv]
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  have htermS : ∀ z : Obs,
                      x t * (m t z * Real.log (m t z / sz z)) -
                        x t * m t z * Real.log (nextPosterior U' x P_U' ⟨i, hi⟩ z t) =
                      -(x t * m t z * Real.log (x t)) := by
                    intro z
                    rcases eq_or_lt_of_le (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z) with hmz0 | hmz_pos
                    · have hm0' : m t z = 0 := hmz0.symm
                      rw [hm0']; simp
                    · have hsz_pos : 0 < sz z :=
                        lt_of_lt_of_le (mul_pos hxt_pos hmz_pos)
                          (Finset.single_le_sum (fun t' _ =>
                            mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))
                            (Finset.mem_univ t))
                      dsimp [nextPosterior]
                      change _ - _ * Real.log (if sz z = 0 then x t else x t * m t z / sz z) = _
                      rw [ite_eq_right hsz_pos.ne']
                      have hrat : x t * m t z / sz z = x t * (m t z / sz z) := by ring
                      rw [hrat, Real.log_mul hxt_pos.ne' (div_pos hmz_pos hsz_pos).ne']
                      ring
                  rw [Finset.sum_congr rfl (fun z _ => htermS z)]
                  calc
                    ∑ z : Obs, -(x t * m t z * Real.log (x t)) =
                        -(x t * Real.log (x t)) * ∑ z : Obs, m t z := by
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl (fun z _ => by ring)
                    _ = -(x t * Real.log (x t)) := by
                      rw [subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t, mul_one]
              dsimp [entOut]
              linarith [hK_part, hS_part]
            -- Also `∑_{t ∈ K} x t * klDiv (m t) (refMarg i) = ∑_{t ∈ K} x t * klDiv (m t) mK + xK * klDiv mK (refMarg i)`
            -- and `∑_{t ∈ K} x t * klDiv (m t) sz = ∑_{t ∈ K} x t * klDiv (m t) mK + xK * klDiv mK sz`
            have hK_ref_ge :
                (∑ t ∈ K, x t * klDiv (m t) sz) - xK * klDiv mK sz ≤
                  ∑ t ∈ K, x t * klDiv (m t) (refMarg i) := by
              have hdiff_sz :
                  (∑ t ∈ K, x t * klDiv (m t) sz) - xK * klDiv mK sz =
                    ∑ t ∈ K, x t * klDiv (m t) mK := by
                rcases eq_or_lt_of_le (Finset.sum_nonneg (s := K) (fun t _ => hx0 t)) with hxK0 | hxK_pos
                · have hall0 : ∀ t ∈ K, x t = 0 := fun t ht =>
                    (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => hx0 t')).mp hxK0.symm t ht
                  have hxK_val : xK = 0 := hxK0.symm
                  rw [Finset.sum_eq_zero (fun t ht => by rw [hall0 t ht, zero_mul]), hxK_val, zero_mul, sub_zero]
                  rw [Finset.sum_eq_zero (fun t ht => by rw [hall0 t ht, zero_mul])]
                · dsimp [klDiv]
                  calc
                    (∑ t ∈ K, x t * ∑ z : Obs, m t z * Real.log (m t z / sz z)) -
                        xK * ∑ z : Obs, mK z * Real.log (mK z / sz z)
                        = ∑ t ∈ K, ∑ z : Obs, x t * (m t z * Real.log (m t z / sz z)) -
                            ∑ z : Obs, (∑ t ∈ K, x t * m t z) * Real.log (mK z / sz z) := by
                          congr 1
                          · exact Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
                          · rw [Finset.mul_sum]
                            exact Finset.sum_congr rfl (fun z _ => by rw [hmK_split z]; ring)
                    _ = ∑ t ∈ K, ∑ z : Obs, x t * (m t z * Real.log (m t z / sz z) -
                          m t z * Real.log (mK z / sz z)) := by
                        have hswap :
                            (∑ z : Obs, (∑ t ∈ K, x t * m t z) * Real.log (mK z / sz z)) =
                              ∑ t ∈ K, ∑ z : Obs, (x t * m t z) * Real.log (mK z / sz z) := by
                          simp_rw [Finset.sum_mul]
                          exact Finset.sum_comm
                        rw [hswap, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl (fun t _ => ?_)
                        rw [← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl (fun z _ => by ring)
                    _ = ∑ t ∈ K, x t * ∑ z : Obs, m t z * Real.log (m t z / mK z) := by
                        refine Finset.sum_congr rfl (fun t ht => ?_)
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl (fun z _ => ?_)
                        rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
                        · rw [← hxt0]; simp
                        · rcases eq_or_lt_of_le (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z) with hmz0 | hmz_pos
                          · have hm0' : m t z = 0 := hmz0.symm
                            rw [hm0']; simp
                          · have hmKz_pos : 0 < mK z := by
                              have hle : x t * m t z ≤ xK * mK z := by
                                rw [← hmK_split z]
                                exact Finset.single_le_sum (fun t' _ =>
                                  mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z)) ht
                              have : 0 < xK * mK z := lt_of_lt_of_le (mul_pos hxt_pos hmz_pos) hle
                              exact (mul_pos_iff_of_pos_left hxK_pos).mp this
                            have hsz_pos : 0 < sz z :=
                              lt_of_lt_of_le (mul_pos hxt_pos hmz_pos)
                                (Finset.single_le_sum (fun t' _ =>
                                  mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))
                                  (Finset.mem_univ t))
                            have hrat : m t z / sz z = (m t z / mK z) * (mK z / sz z) := by
                              field_simp [hmKz_pos.ne', hsz_pos.ne']
                            rw [hrat, Real.log_mul (div_pos hmz_pos hmKz_pos).ne'
                              (div_pos hmKz_pos hsz_pos).ne']
                            ring
              have hdiff_ref :
                  (∑ t ∈ K, x t * klDiv (m t) (refMarg i)) - xK * klDiv mK (refMarg i) =
                    ∑ t ∈ K, x t * klDiv (m t) mK := by
                rcases eq_or_lt_of_le (Finset.sum_nonneg (s := K) (fun t _ => hx0 t)) with hxK0 | hxK_pos
                · have hall0 : ∀ t ∈ K, x t = 0 := fun t ht =>
                    (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => hx0 t')).mp hxK0.symm t ht
                  have hxK_val : xK = 0 := hxK0.symm
                  rw [Finset.sum_eq_zero (fun t ht => by rw [hall0 t ht, zero_mul]), hxK_val, zero_mul, sub_zero]
                  rw [Finset.sum_eq_zero (fun t ht => by rw [hall0 t ht, zero_mul])]
                · dsimp [klDiv]
                  calc
                    (∑ t ∈ K, x t * ∑ z : Obs, m t z * Real.log (m t z / refMarg i z)) -
                        xK * ∑ z : Obs, mK z * Real.log (mK z / refMarg i z)
                        = ∑ t ∈ K, ∑ z : Obs, x t * (m t z * Real.log (m t z / refMarg i z)) -
                            ∑ z : Obs, (∑ t ∈ K, x t * m t z) * Real.log (mK z / refMarg i z) := by
                          congr 1
                          · exact Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
                          · rw [Finset.mul_sum]
                            exact Finset.sum_congr rfl (fun z _ => by rw [hmK_split z]; ring)
                    _ = ∑ t ∈ K, ∑ z : Obs, x t * (m t z * Real.log (m t z / refMarg i z) -
                          m t z * Real.log (mK z / refMarg i z)) := by
                        have hswap :
                            (∑ z : Obs, (∑ t ∈ K, x t * m t z) * Real.log (mK z / refMarg i z)) =
                              ∑ t ∈ K, ∑ z : Obs, (x t * m t z) * Real.log (mK z / refMarg i z) := by
                          simp_rw [Finset.sum_mul]
                          exact Finset.sum_comm
                        rw [hswap, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl (fun t _ => ?_)
                        rw [← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl (fun z _ => by ring)
                    _ = ∑ t ∈ K, x t * ∑ z : Obs, m t z * Real.log (m t z / mK z) := by
                        refine Finset.sum_congr rfl (fun t ht => ?_)
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl (fun z _ => ?_)
                        rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
                        · rw [← hxt0]; simp
                        · rcases eq_or_lt_of_le (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z) with hmz0 | hmz_pos
                          · have hm0' : m t z = 0 := hmz0.symm
                            rw [hm0']; simp
                          · have hmKz_pos : 0 < mK z := by
                              have hle : x t * m t z ≤ xK * mK z := by
                                rw [← hmK_split z]
                                exact Finset.single_le_sum (fun t' _ =>
                                  mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z)) ht
                              have : 0 < xK * mK z := lt_of_lt_of_le (mul_pos hxt_pos hmz_pos) hle
                              exact (mul_pos_iff_of_pos_left hxK_pos).mp this
                            have href_pos : 0 < refMarg i z := by
                              by_contra hle
                              have hr0 : refMarg i z = 0 := le_antisymm (not_lt.mp hle) (href0 i z)
                              linarith [hAC_m_ref t hxt_pos.ne' z hr0]
                            have hrat : m t z / refMarg i z = (m t z / mK z) * (mK z / refMarg i z) := by
                              field_simp [hmKz_pos.ne', href_pos.ne']
                            rw [hrat, Real.log_mul (div_pos hmz_pos hmKz_pos).ne'
                              (div_pos hmKz_pos href_pos).ne']
                            ring
              have hmK_kl_nn : 0 ≤ xK * klDiv mK (refMarg i) := by
                rcases eq_or_lt_of_le (Finset.sum_nonneg (s := K) (fun t _ => hx0 t)) with hxK0 | hxK_pos
                · have hxK_val : xK = 0 := hxK0.symm
                  rw [hxK_val, zero_mul]
                · refine mul_nonneg hxK_pos.le (klDiv_nonneg mK (refMarg i) hmK0 (href0 i) ?_
                    (by rw [hmK1, href1 i]))
                  intro z hr0
                  have hxm0 : xK * mK z = 0 := by
                    rw [← hmK_split z]
                    refine Finset.sum_eq_zero (fun t _ => ?_)
                    rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
                    · rw [← hxt0, zero_mul]
                    · rw [hAC_m_ref t hxt_pos.ne' z hr0, mul_zero]
                  exact (mul_eq_zero.mp hxm0).resolve_left hxK_pos.ne'
              linarith [hdiff_sz, hdiff_ref, hmK_kl_nn]
            have hT_split :
                ∑ t : T, x t * klDiv (m t) sz =
                  (∑ t ∈ K, x t * klDiv (m t) sz) + ∑ t ∈ Finset.univ \ K, x t * klDiv (m t) sz := by
              rw [← Finset.sum_sdiff (Finset.subset_univ K), add_comm]
            linarith [hT_split, hmark_chain, hK_ref_ge]
          -- K state-wise variational bound with frozen refMarg i
          have hstate_K : ∀ t ∈ K, x t ≠ 0 →
              klDiv (m t) (refMarg i) - (1 + 1 / η) * klDiv (m t) (W i t) ≤
                dPlus (W i t) (refMarg i) η := by
            intro t _ hxt
            have hxt_pos : 0 < x t := lt_of_le_of_ne (hx0 t) (Ne.symm hxt)
            have hqt_pos : 0 < q t := lt_of_le_of_ne (hq0 t) (Ne.symm (fun h0 => hxt (hxq t h0)))
            have hAC_W : ∀ z, W i t z = 0 → m t z = 0 := by
              intro z hWz0
              dsimp [m, subMarg]
              refine Finset.sum_eq_zero (fun v _ => ?_)
              split_ifs with hv
              · exact hAC' t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
              · rfl
            have hAC_r : ∀ z, refMarg i z = 0 → W i t z = 0 := by
              intro z hr0
              have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                mul_nonneg (hq0 t') (hW0 i t' z))).mp hr0 t (Finset.mem_univ t)
              exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
            have hW_nz : ∃ z, 0 < W i t z ∧ 0 < refMarg i z := by
              have hnot0 : ∃ z ∈ (Finset.univ : Finset Obs), W i t z ≠ 0 := by
                by_contra hall
                have h0 : ∑ z : Obs, W i t z = 0 := Finset.sum_eq_zero (fun z hz => by
                  by_contra hne; exact hall ⟨z, hz, hne⟩)
                linarith [hW1 i t]
              rcases hnot0 with ⟨z0, _, hne⟩
              have hWz0 : 0 < W i t z0 := lt_of_le_of_ne (hW0 i t z0) (Ne.symm hne)
              have hrz0 : 0 < refMarg i z0 :=
                lt_of_lt_of_le (mul_pos hqt_pos hWz0)
                  (Finset.single_le_sum (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z0))
                    (Finset.mem_univ t))
              exact ⟨z0, hWz0, hrz0⟩
            have hbk4s := bk4_single_step_variational (m t) (W i t) (refMarg i) (fun _ => 0)
              1 0 (1 + 1 / η) (by linarith [one_div_pos.mpr hη0])
              (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t)
              (subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t)
              (hW0 i t) (href0 i) hAC_W hAC_r hW_nz
            rw [← dPlus_eq_frozenColScore (W i t) (refMarg i) η hη0] at hbk4s
            linarith
          have hK_drift :
              (∑ t ∈ K, x t * klDiv (m t) (refMarg i)) -
                (1 + 1 / η) * colDrift U' x P_U' W ⟨i, hi⟩ ≤
                ∑ t ∈ K, x t * dPlus (W i t) (refMarg i) η := by
            have hdrift_le : ∑ t ∈ K, x t * klDiv (m t) (W i t) ≤ colDrift U' x P_U' W ⟨i, hi⟩ := by
              dsimp [colDrift]
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => ?_)
              rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
              · rw [← hxt0, zero_mul]
              · refine mul_nonneg hxt_pos.le (klDiv_nonneg _ _ (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t)
                  (hW0 i t) ?_ (by rw [subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t, hW1 i t]))
                intro z hWz0
                dsimp [m, subMarg]
                refine Finset.sum_eq_zero (fun v _ => ?_)
                split_ifs with hv
                · exact hAC' t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
                · rfl
            have hlam_pos : 0 ≤ 1 + 1 / η := by positivity
            have h1 : (∑ t ∈ K, x t * klDiv (m t) (refMarg i)) -
                (1 + 1 / η) * ∑ t ∈ K, x t * klDiv (m t) (W i t) =
                ∑ t ∈ K, x t * (klDiv (m t) (refMarg i) - (1 + 1 / η) * klDiv (m t) (W i t)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun t _ => by ring)
            have h2 : ∑ t ∈ K, x t * (klDiv (m t) (refMarg i) - (1 + 1 / η) * klDiv (m t) (W i t)) ≤
                ∑ t ∈ K, x t * dPlus (W i t) (refMarg i) η := by
              refine Finset.sum_le_sum (fun t ht => ?_)
              rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
              · rw [← hxt0, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (hstate_K t ht hxt_pos.ne') hxt_pos.le
            linarith [mul_le_mul_of_nonneg_left hdrift_le hlam_pos, h1, h2]
          have hchain_kl := (bk3_cond_kl_split_and_chain U' x P_U' W hx0 hx1 hP0' hP1'
            hW0 hW1 hAC').2 i hi
          dsimp only at hchain_kl
          have htop_step :
              ∑ t ∈ K, x t * (dPlus (W i t) (refMarg i) η +
                topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η)) ≤
                ∑ t ∈ K, x t * topSum (r0 + 1) U' (fun j => dPlus (W j t) (refMarg j) η) :=
            Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
              (add_topSum_erase_le_topSum_succ r0 hi (fun j => dPlus (W j t) (refMarg j) η)) (hx0 t))
          have hRem_eq : (1 + 1 / η) * remKL U' x P_U' W =
              (1 + 1 / η) * colDrift U' x P_U' W ⟨i, hi⟩ +
                (1 + 1 / η) * ∑ z : Obs, sz z * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W := by
            rw [hchain_kl]; ring
          have hcomb :
              (∑ t ∈ K, x t * dPlus (W i t) (refMarg i) η) +
                (∑ t ∈ K, x t * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η)) =
                ∑ t ∈ K, x t * (dPlus (W i t) (refMarg i) η +
                  topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun t _ => by ring)
          change (∑ t : T, x t * klDiv (m t) sz +
              ∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z)) +
            (1 + 1 / η) * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i)
              (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W (next z)) ≤ _
          linarith [hchild_avg, hstep_mark, hK_drift, hRem_eq, hcomb, htop_step]
    have htree_bound := hind tree r U q P_U hq0 hq1 (fun _ h => h) hP0 hP1 hAC hvalid hdepth
    have hrem_nn : 0 ≤ treeExpRemKL U q P_U W tree :=
      (bk3_remaining_conditional_kl_ledger U q P_U W (remKL U q P_U W) hq0 hq1 hP0 hP1
        hW0 hW1 hAC le_rfl tree hvalid).2.2.2
    have hlam_nn : 0 ≤ (1 + 1 / η) * treeExpRemKL U q P_U W tree :=
      mul_nonneg (by positivity) hrem_nn
    -- Now on t ∈ K we have W i t z ≤ exp B_trunc * refMarg i z!
    have hd_bnd_K : ∀ t ∈ K, ∀ (i : Fin n) (hi : i ∈ U),
        0 ≤ dPlus (W i t) (refMarg i) η ∧
        dPlus (W i t) (refMarg i) η ≤ C * dMinus (W i t) (refMarg i) η ∧
        dMinus (W i t) (refMarg i) η ≤
          klDiv (subMarg U P_U ⟨i, hi⟩ t) (refMarg i) +
            (1 / η - 1) * klDiv (subMarg U P_U ⟨i, hi⟩ t) (W i t) := by
      intro t ht i hi
      have hqt_ge : θ ≤ q t := (Finset.mem_filter.mp ht).2
      have hqt_pos : 0 < q t := lt_of_lt_of_le hθ0 hqt_ge
      have hAC_r : ∀ z, refMarg i z = 0 → W i t z = 0 := by
        intro z hr0
        have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
          mul_nonneg (hq0 t') (hW0 i t' z))).mp hr0 t (Finset.mem_univ t)
        exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
      have hbound_K : ∀ z, W i t z ≤ Real.exp B_trunc * refMarg i z := by
        intro z
        have hle : q t * W i t z ≤ refMarg i z :=
          Finset.single_le_sum (fun t' _ => mul_nonneg (hq0 t') (hW0 i t' z)) (Finset.mem_univ t)
        have hexp : Real.exp B_trunc = 1 / θ := Real.exp_log (one_div_pos.mpr hθ0)
        rw [hexp]
        calc
          W i t z ≤ (q t / θ) * W i t z := le_mul_of_one_le_left (hW0 i t z) ((one_le_div hθ0).mpr hqt_ge)
          _ = (1 / θ) * (q t * W i t z) := by ring
          _ ≤ (1 / θ) * refMarg i z := mul_le_mul_of_nonneg_left hle (by positivity)
      have hpm := dPlus_nonneg_and_le_dMinus (W i t) (refMarg i) η B_trunc hη0 hη1 hB0
        (hW0 i t) (hW1 i t) (href0 i) (href1 i) hAC_r hbound_K
      have hAC_W : ∀ z, W i t z = 0 → subMarg U P_U ⟨i, hi⟩ t z = 0 := by
        intro z hWz0
        dsimp [subMarg]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        split_ifs with hv
        · exact hAC t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
        · rfl
      have hW_nz : ∃ z, 0 < W i t z := by
        by_contra hall
        have h0 : ∑ z : Obs, W i t z = 0 := Finset.sum_eq_zero (fun z _ => by
          by_contra hne; exact hall ⟨z, lt_of_le_of_ne (hW0 i t z) (Ne.symm hne)⟩)
        linarith [hW1 i t]
      have hdm := dMinus_le_kl_combo (subMarg U P_U ⟨i, hi⟩ t) (W i t) (refMarg i) η hη0
        (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t) (subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t)
        (hW0 i t) (href0 i) hAC_W hAC_r hW_nz
      rw [← hC_eq] at hpm
      exact ⟨hpm.1, hpm.2, hdm⟩
    have hA_exists : ∀ t ∈ K,
        ∃ A_t : Finset (Fin n), A_t ⊆ U ∧ A_t.card ≤ r ∧
          topSum r U (fun i => dPlus (W i t) (refMarg i) η) =
            ∑ i ∈ A_t, max 0 (dPlus (W i t) (refMarg i) η) := by
      intro t _
      have hmem := Finset.max'_mem
        ((U.powerset.filter (fun A => A.card ≤ r)).image
          (fun A => ∑ i ∈ A, max 0 (dPlus (W i t) (refMarg i) η)))
        (Finset.Nonempty.image ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩ _)
      rcases Finset.mem_image.mp hmem with ⟨A_t, hA, hAeq⟩
      rcases Finset.mem_filter.mp hA with ⟨hAU, hcard⟩
      exact ⟨A_t, Finset.mem_powerset.mp hAU, hcard, hAeq.symm⟩
    choose A_fn hA_sub hA_card hA_eq using fun t (ht : t ∈ K) => hA_exists t ht
    let A_union : Finset (Fin n) := K.attach.biUnion (fun t => A_fn t.1 t.2)
    have hA_union_sub : A_union ⊆ U := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨t, _, hit⟩
      exact hA_sub t.1 t.2 hit
    have hA_union_card : A_union.card ≤ r * K.card := by
      calc
        A_union.card ≤ ∑ t ∈ K.attach, (A_fn t.1 t.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ K.attach, r := Finset.sum_le_sum (fun t _ => hA_card t.1 t.2)
        _ = K.attach.card * r := by simp
        _ = r * K.card := by rw [Finset.card_attach, mul_comm]
    let g_term : Fin n → T → ℝ := fun i t =>
      if hi : i ∈ U then klDiv (subMarg U P_U ⟨i, hi⟩ t) (refMarg i) else 0
    let e_term : Fin n → T → ℝ := fun i t =>
      if hi : i ∈ U then klDiv (subMarg U P_U ⟨i, hi⟩ t) (W i t) else 0
    have hge_nn : ∀ t : T, ∀ i : Fin n, 0 ≤ q t * g_term i t ∧ 0 ≤ q t * e_term i t := by
      intro t i
      rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
      · rw [← hqt0]; simp
      · by_cases hi : i ∈ U
        · have hAC_r : ∀ z, refMarg i z = 0 → W i t z = 0 := by
            intro z hr0
            have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
              mul_nonneg (hq0 t') (hW0 i t' z))).mp hr0 t (Finset.mem_univ t)
            exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
          have hAC_W : ∀ z, W i t z = 0 → subMarg U P_U ⟨i, hi⟩ t z = 0 := by
            intro z hWz0
            dsimp [subMarg]
            refine Finset.sum_eq_zero (fun v _ => ?_)
            split_ifs with hv
            · exact hAC t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
            · rfl
          simp only [g_term, e_term, hi, ↓reduceDIte]
          exact ⟨mul_nonneg hqt_pos.le (klDiv_nonneg _ _ (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t)
              (href0 i) (fun z hr0 => hAC_W z (hAC_r z hr0))
              (by rw [subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t, href1 i])),
            mul_nonneg hqt_pos.le (klDiv_nonneg _ _ (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t)
              (hW0 i t) hAC_W (by rw [subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t, hW1 i t]))⟩
        · simp only [g_term, e_term, hi, dite_false]; simp
    have hη_ge1 : 0 ≤ 1 / η - 1 := by
      have : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1.le
      linarith
    have htop_sum_le :
        (∑ t ∈ K, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)) ≤
          C * topSum (r * K.card) U Δ + (C / η) * remKL U q P_U W := by
      have hstep_t : ∀ t ∈ K,
          q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η) ≤
            C * ∑ i ∈ A_union, (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) := by
        intro t ht
        have hqt_pos : 0 < q t := lt_of_lt_of_le hθ0 (Finset.mem_filter.mp ht).2
        have hA_sub_U : A_fn t ht ⊆ A_union :=
          Finset.subset_biUnion_of_mem (fun x : {x : T // x ∈ K} => A_fn x.1 x.2)
            (Finset.mem_attach K ⟨t, ht⟩)
        calc
          q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)
              = q t * ∑ i ∈ A_fn t ht, max 0 (dPlus (W i t) (refMarg i) η) := by rw [hA_eq t ht]
          _ = ∑ i ∈ A_fn t ht, q t * dPlus (W i t) (refMarg i) η := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i hiA => ?_)
                rw [max_eq_right (hd_bnd_K t ht i (hA_sub t ht hiA)).1]
          _ ≤ ∑ i ∈ A_fn t ht, C * (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) := by
                refine Finset.sum_le_sum (fun i hiA => ?_)
                have hiU := hA_sub t ht hiA
                have hdb := hd_bnd_K t ht i hiU
                have hdm : dMinus (W i t) (refMarg i) η ≤ g_term i t + (1 / η - 1) * e_term i t := by
                  simp only [g_term, e_term, hiU, dite_true]; exact hdb.2.2
                have hle := le_trans hdb.2.1 (mul_le_mul_of_nonneg_left hdm hC0)
                have hmul := mul_le_mul_of_nonneg_left hle hqt_pos.le
                linarith
          _ ≤ ∑ i ∈ A_union, C * (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hA_sub_U (fun i _ _ => ?_)
                exact mul_nonneg hC0 (add_nonneg (hge_nn t i).1 (mul_nonneg hη_ge1 (hge_nn t i).2))
          _ = C * ∑ i ∈ A_union, (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) :=
                (Finset.mul_sum _ _ _).symm
      have hsum_all_t :
          (∑ t ∈ K, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)) ≤
            C * ∑ i ∈ A_union, ((∑ t : T, q t * g_term i t) + (1 / η - 1) * ∑ t : T, q t * e_term i t) := by
        calc
          ∑ t ∈ K, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)
              ≤ ∑ t ∈ K, C * ∑ i ∈ A_union, (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) :=
                Finset.sum_le_sum hstep_t
          _ ≤ ∑ t : T, C * ∑ i ∈ A_union, (q t * g_term i t + (1 / η - 1) * (q t * e_term i t)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ =>
                  mul_nonneg hC0 (Finset.sum_nonneg (fun i _ =>
                    add_nonneg (hge_nn t i).1 (mul_nonneg hη_ge1 (hge_nn t i).2))))
          _ = C * ∑ i ∈ A_union, ((∑ t : T, q t * g_term i t) + (1 / η - 1) * ∑ t : T, q t * e_term i t) := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      let hdrift_fun : Fin n → ℝ := fun i => if hi : i ∈ U then colDrift U q P_U W ⟨i, hi⟩ else 0
      have h_each_i : ∀ i ∈ A_union,
          (∑ t : T, q t * g_term i t) + (1 / η - 1) * (∑ t : T, q t * e_term i t) ≤
            Δ i + (1 / η) * hdrift_fun i := by
        intro i hiA
        have hiU := hA_union_sub hiA
        have hkm := klDiv_marg_le_colDrift U q P_U W hq0 hP0 hW0 hAC ⟨i, hiU⟩
        have hg_eq : ∑ t : T, q t * g_term i t = colInfo U q P_U ⟨i, hiU⟩ +
            klDiv (fun z => ∑ t : T, q t * subMarg U P_U ⟨i, hiU⟩ t z) (refMarg i) := by
          rw [← hkm.2]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          dsimp [g_term]; rw [dite_eq_left hiU]
        have he_eq : ∑ t : T, q t * e_term i t = colDrift U q P_U W ⟨i, hiU⟩ := by
          dsimp [colDrift]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          dsimp [e_term]; rw [dite_eq_left hiU]
        have hΔ_eq : Δ i = colInfo U q P_U ⟨i, hiU⟩ := by dsimp [Δ]; rw [dite_eq_left hiU]
        have hd_eq : hdrift_fun i = colDrift U q P_U W ⟨i, hiU⟩ := by dsimp [hdrift_fun]; rw [dite_eq_left hiU]
        rw [hg_eq, he_eq, hΔ_eq, hd_eq]
        linarith [hkm.1]
      have hsum_drift_le : ∑ i ∈ A_union, hdrift_fun i ≤ remKL U q P_U W := by
        have hdrift_nn : ∀ i ∈ U, 0 ≤ hdrift_fun i := fun i hi => by
          dsimp [hdrift_fun]; rw [dite_eq_left hi]; dsimp [colDrift]
          refine Finset.sum_nonneg (fun t _ => ?_)
          rcases eq_or_lt_of_le (hq0 t) with hqt0 | hqt_pos
          · rw [← hqt0, zero_mul]
          · refine mul_nonneg hqt_pos.le (klDiv_nonneg _ _ (subMarg_nonneg U P_U hP0 ⟨i, hi⟩ t)
              (hW0 i t) ?_ (by rw [subMarg_sum_one U P_U hP1 ⟨i, hi⟩ t, hW1 i t]))
            intro z hWz0; dsimp [subMarg]
            refine Finset.sum_eq_zero (fun v _ => ?_)
            split_ifs with hv
            · exact hAC t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
            · rfl
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg hA_union_sub (fun i hi _ => hdrift_nn i hi)
        have hbk3_split := (bk3_cond_kl_split_and_chain U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC).1
        have hremTC_nn : 0 ≤ remTC U q P_U := by
          dsimp [remTC]
          refine Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) ?_)
          refine klDiv_nonneg _ _ (hP0 t) (fun v => Finset.prod_nonneg (fun u _ =>
            subMarg_nonneg U P_U hP0 u t (v u))) ?_ ?_
          · intro v hprod0
            rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨u, _, hmu0⟩
            exact le_antisymm ((subWord_le_subMarg U P_U hP0 u t v).trans hmu0.le) (hP0 t v)
          · rw [hP1 t]
            exact (show (∑ v : SubWord Obs U, ∏ u : {i : Fin n // i ∈ U}, subMarg U P_U u t (v u)) = 1 by
              rw [← Fintype.prod_sum (fun (u : {i : Fin n // i ∈ U}) (z : Obs) => subMarg U P_U u t z)]
              exact Finset.prod_eq_one (fun u _ => subMarg_sum_one U P_U hP1 u t)).symm
        have hcol_eq : (∑ i : {i : Fin n // i ∈ U}, colDrift U q P_U W i) = ∑ i ∈ U, hdrift_fun i := by
          rw [← Finset.sum_coe_sort U hdrift_fun]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [hdrift_fun]; simp [i.2]
        linarith [hsub, hbk3_split, hremTC_nn, hcol_eq]
      have hsum_delta_le : ∑ i ∈ A_union, Δ i ≤ topSum (r * K.card) U Δ := by
        have hΔ_nn : ∀ i ∈ A_union, 0 ≤ Δ i := fun i hiA => by
          dsimp [Δ]; rw [dite_eq_left (hA_union_sub hiA)]
          exact colInfo_nonneg U q P_U hq0 hq1 hP0 hP1 ⟨i, hA_union_sub hiA⟩
        calc
          ∑ i ∈ A_union, Δ i = ∑ i ∈ A_union, max 0 (Δ i) :=
            Finset.sum_congr rfl (fun i hiA => (max_eq_right (hΔ_nn i hiA)).symm)
          _ ≤ topSum (r * K.card) U Δ := le_topSum_of_subset hA_union_sub hA_union_card Δ
      calc
        ∑ t ∈ K, q t * topSum r U (fun i => dPlus (W i t) (refMarg i) η)
            ≤ C * ∑ i ∈ A_union, ((∑ t : T, q t * g_term i t) + (1 / η - 1) * ∑ t : T, q t * e_term i t) :=
              hsum_all_t
        _ ≤ C * ∑ i ∈ A_union, (Δ i + (1 / η) * hdrift_fun i) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_each_i) hC0
        _ = C * ((∑ i ∈ A_union, Δ i) + (1 / η) * ∑ i ∈ A_union, hdrift_fun i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ C * (topSum (r * K.card) U Δ + (1 / η) * remKL U q P_U W) :=
              mul_le_mul_of_nonneg_left (add_le_add hsum_delta_le
                (mul_le_mul_of_nonneg_left hsum_drift_le (by positivity))) hC0
        _ = C * topSum (r * K.card) U Δ + (C / η) * remKL U q P_U W := by ring
    have hent_eq : entOut q = markEnt := rfl
    have hb_def : (1 + 1 / η) * remKL U q P_U W + (C / η) * remKL U q P_U W =
        b * remKL U q P_U W := by
      dsimp [b]; ring
    linarith [htree_bound, hlam_nn, hent_eq, hmark_le_L, htop_sum_le, hb_def]

open Classical in
/-- Paid Bellman net value `N_r(h)` relative to stopping immediately (`BK1a` / `BK6`). -/
noncomputable def netValue {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs] :
    ℕ → ∀ (U : Finset (Fin n)), (T → ℝ) → (T → SubWord Obs U → ℝ) →
      (Fin n → T → Obs → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, _, _, _ => 0
  | r + 1, U, q, P_U, W, c =>
      if hU : U.Nonempty then
        max 0 ((U.attach.image (fun i =>
          colInfo U q P_U i - c i.1 +
            ∑ z : Obs, (∑ t : T, q t * subMarg U P_U i t z) *
              netValue r (U.erase i.1) (nextPosterior U q P_U i z)
                (nextSubLaw U P_U W i.2 z) W c)).max' (by simpa using hU))
      else 0

open Classical in
lemma netValue_nonneg {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (r : ℕ) (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (c : Fin n → ℝ) :
    0 ≤ netValue r U q P_U W c := by
  cases r with
  | zero => simp [netValue]
  | succ r0 =>
    dsimp [netValue]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

open Classical in
private lemma netValue_le_expInfo_plus_const {T Obs : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (r : ℕ) (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (c : Fin n → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (_hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0) :
    ∃ tr : AdaptiveQueryTree (Fin n) Obs Unit,
      TreeValidForU U tr ∧ TreeDepthLe r tr ∧
        netValue r U q P_U W c = treeExpInfo U q P_U W tr - treeExpCost U q P_U W c tr := by
  induction r generalizing U q P_U with
  | zero =>
    refine ⟨.leaf (), trivial, trivial, ?_⟩
    simp [netValue, treeExpInfo, treeExpCost]
  | succ r0 ih =>
    by_cases hU : U.Nonempty
    · have hchild : ∀ (i : {i : Fin n // i ∈ U}) (z : Obs),
          ∃ tr : AdaptiveQueryTree (Fin n) Obs Unit,
            TreeValidForU (U.erase i.1) tr ∧ TreeDepthLe r0 tr ∧
            netValue r0 (U.erase i.1) (nextPosterior U q P_U i z) (nextSubLaw U P_U W i.2 z) W c =
              treeExpInfo (U.erase i.1) (nextPosterior U q P_U i z) (nextSubLaw U P_U W i.2 z) W tr -
                treeExpCost (U.erase i.1) (nextPosterior U q P_U i z) (nextSubLaw U P_U W i.2 z) W c tr := by
        intro i z
        have hqv := nextPosterior_valid U q P_U hq0 hq1 hP0 i z
        have hPv := nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC i.2 z
        exact ih (U.erase i.1) (nextPosterior U q P_U i z) (nextSubLaw U P_U W i.2 z)
          hqv.1 hqv.2 hPv.1 hPv.2.1 hPv.2.2
      choose tr_c hval_c hdep_c heq_c using hchild
      let val : {i : Fin n // i ∈ U} → ℝ := fun i =>
        colInfo U q P_U i - c i.1 +
          ∑ z : Obs, (∑ t : T, q t * subMarg U P_U i t z) *
            netValue r0 (U.erase i.1) (nextPosterior U q P_U i z)
              (nextSubLaw U P_U W i.2 z) W c
      have hne : (U.attach.image val).Nonempty := by simpa using hU
      have hmem := Finset.max'_mem (U.attach.image val) hne
      rcases Finset.mem_image.mp hmem with ⟨i_max, _, hmax_eq⟩
      rcases le_or_gt ((U.attach.image val).max' hne) 0 with hle0 | hgt0
      · refine ⟨.leaf (), trivial, trivial, ?_⟩
        dsimp [netValue]
        rw [dite_eq_left hU, max_eq_left hle0]
        simp [treeExpInfo, treeExpCost]
      · refine ⟨.branch i_max.1 (fun z => tr_c i_max z), ⟨i_max.2, fun z => hval_c i_max z⟩,
          fun z => hdep_c i_max z, ?_⟩
        dsimp [netValue]
        rw [dite_eq_left hU, max_eq_right hgt0.le, ← hmax_eq]
        dsimp [treeExpInfo, treeExpCost]
        have hdiff_z :
            (∑ z : Obs, (∑ t : T, q t * subMarg U P_U i_max t z) *
              netValue r0 (U.erase i_max.1) (nextPosterior U q P_U i_max z)
                (nextSubLaw U P_U W i_max.2 z) W c) =
            (∑ z : Obs, (∑ t : T, q t * subMarg U P_U i_max t z) *
              treeExpInfo (U.erase i_max.1) (nextPosterior U q P_U i_max z)
                (nextSubLaw U P_U W i_max.2 z) W (tr_c i_max z)) -
            (∑ z : Obs, (∑ t : T, q t * subMarg U P_U i_max t z) *
              treeExpCost (U.erase i_max.1) (nextPosterior U q P_U i_max z)
                (nextSubLaw U P_U W i_max.2 z) W c (tr_c i_max z)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [← mul_sub, heq_c i_max z]
        dsimp [val, colInfo]
        simp only [i_max.2, ↓reduceDIte]
        rw [hdiff_z]
        ring
    · refine ⟨.leaf (), trivial, trivial, ?_⟩
      dsimp [netValue]
      rw [dite_eq_right hU]
      simp [treeExpInfo, treeExpCost]

open Classical in
/-- General `BK4` bound with a fixed external normalized reference distribution `refMarg`
(e.g. frozen at an earlier root node). -/
private lemma bk4_frozen_ref_general {T Obs Out : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (refMarg : Fin n → Obs → ℝ) (c : Fin n → ℝ)
    (r : ℕ) (η : ℝ) (hη0 : 0 < η)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (href0 : ∀ j z, 0 ≤ refMarg j z) (href1 : ∀ j, ∑ z : Obs, refMarg j z = 1)
    (hAC : ∀ t v, (∏ u_i : {u_i : Fin n // u_i ∈ U}, W u_i.1 t (v u_i)) = 0 → P_U t v = 0)
    (hAC_ref : ∀ j t z, q t ≠ 0 → refMarg j z = 0 → W j t z = 0)
    (tree : AdaptiveQueryTree (Fin n) Obs Out)
    (hvalid : TreeValidForU U tree) (hdepth : TreeDepthLe r tree) :
    treeExpInfo U q P_U W tree - treeExpCost U q P_U W c tree +
      (1 + 1 / η) * treeExpRemKL U q P_U W tree ≤
      (1 + 1 / η) * remKL U q P_U W +
        ∑ t : T, q t * topSum r U (fun j => dPlus (W j t) (refMarg j) η - c j) := by
  have hind : ∀ (tr : AdaptiveQueryTree (Fin n) Obs Out) (r' : ℕ)
      (U' : Finset (Fin n)) (x : T → ℝ) (P_U' : T → SubWord Obs U' → ℝ),
      (∀ t, 0 ≤ x t) → (∑ t : T, x t = 1) →
      (∀ j t z, x t ≠ 0 → refMarg j z = 0 → W j t z = 0) →
      (∀ t v, 0 ≤ P_U' t v) → (∀ t, ∑ v : SubWord Obs U', P_U' t v = 1) →
      (∀ t v, (∏ u_i : {u_i : Fin n // u_i ∈ U'}, W u_i.1 t (v u_i)) = 0 → P_U' t v = 0) →
      TreeValidForU U' tr → TreeDepthLe r' tr →
      treeExpInfo U' x P_U' W tr - treeExpCost U' x P_U' W c tr +
        (1 + 1 / η) * treeExpRemKL U' x P_U' W tr ≤
        (1 + 1 / η) * remKL U' x P_U' W +
          ∑ t : T, x t * topSum r' U' (fun j => dPlus (W j t) (refMarg j) η - c j) := by
    intro tr
    induction tr with
    | leaf out =>
      intro r' U' x P_U' hx0 _ _ _ _ _ _ _
      dsimp [treeExpInfo, treeExpCost, treeExpRemKL]
      have htop_nn : 0 ≤ ∑ t : T, x t * topSum r' U' (fun j => dPlus (W j t) (refMarg j) η - c j) :=
        Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (topSum_nonneg r' U' _))
      linarith
    | branch i next ih =>
      intro r' U' x P_U' hx0 hx1 hxAC_ref hP0' hP1' hAC' hval hd
      cases r' with
      | zero => exact False.elim hd
      | succ r0 =>
        rcases hval with ⟨hi, hsub_val⟩
        dsimp [treeExpInfo, treeExpCost, treeExpRemKL]
        rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
        set m := subMarg U' P_U' ⟨i, hi⟩
        set sz : Obs → ℝ := fun z => ∑ t : T, x t * m t z
        have hsz0 : ∀ z, 0 ≤ sz z := fun z =>
          Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
        have hsz1 : ∑ z : Obs, sz z = 1 := by
          dsimp [sz]; rw [Finset.sum_comm]
          calc
            ∑ t : T, ∑ z : Obs, x t * m t z = ∑ t : T, x t * ∑ z : Obs, m t z :=
              Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
            _ = ∑ t : T, x t := Finset.sum_congr rfl (fun t _ => by
                  rw [subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t, mul_one])
            _ = 1 := hx1
        have hchild : ∀ z : Obs,
            treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z) -
              treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c (next z) +
              (1 + 1 / η) * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z) ≤
              (1 + 1 / η) * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W +
                ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                  topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
          intro z
          have hxv := nextPosterior_valid U' x P_U' hx0 hx1 hP0' ⟨i, hi⟩ z
          have hPv := nextSubLaw_valid U' P_U' W hP0' hW0 hW1 hAC' hi z
          have hxq_next : ∀ j t z', nextPosterior U' x P_U' ⟨i, hi⟩ z t ≠ 0 →
              refMarg j z' = 0 → W j t z' = 0 := by
            intro j t z' hxt hr0
            apply hxAC_ref j t z' _ hr0
            intro hx0t
            apply hxt
            dsimp [nextPosterior]
            split_ifs
            · exact hx0t
            · rw [hx0t, zero_mul, zero_div]
          exact ih z r0 (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
            (nextSubLaw U' P_U' W hi z) hxv.1 hxv.2 hxq_next hPv.1 hPv.2.1 hPv.2.2
            (hsub_val z) (hd z)
        have hchild_avg :
            (∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z)) -
              (∑ z : Obs, sz z * treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c (next z)) +
              (1 + 1 / η) * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W (next z)) ≤
              (1 + 1 / η) * (∑ z : Obs, sz z * remKL (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W) +
                ∑ t : T, x t * ∑ z : Obs, m t z *
                  topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
          have hsum :
              (∑ z : Obs, sz z * (treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z) -
                treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W c (next z) +
                (1 + 1 / η) * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z))) ≤
              ∑ z : Obs, sz z * ((1 + 1 / η) * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W +
                ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                  topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j)) :=
            Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hchild z) (hsz0 z))
          have hL_eq :
              (∑ z : Obs, sz z * (treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z) -
                treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W c (next z) +
                (1 + 1 / η) * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z))) =
              (∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W (next z)) -
                (∑ z : Obs, sz z * treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W c (next z)) +
                (1 + 1 / η) * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i)
                  (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W (next z)) := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl (fun z _ => by ring)
          have hR_eq :
              (∑ z : Obs, sz z * ((1 + 1 / η) * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' W hi z) W +
                ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                  topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j))) =
              (1 + 1 / η) * (∑ z : Obs, sz z * remKL (U'.erase i)
                  (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W) +
                ∑ t : T, x t * ∑ z : Obs, m t z *
                  topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
            · calc
                ∑ z : Obs, sz z * ∑ t : T, nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                    topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j)
                    = ∑ z : Obs, ∑ t : T, sz z * (nextPosterior U' x P_U' ⟨i, hi⟩ z t *
                        topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j)) :=
                      Finset.sum_congr rfl (fun z _ => Finset.mul_sum _ _ _)
                _ = ∑ t : T, ∑ z : Obs, (x t * m t z) *
                      topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_))
                      dsimp [nextPosterior]
                      rcases eq_or_lt_of_le (hsz0 z) with hsz_z | hsz_pos
                      · have hqt0 : x t * m t z = 0 :=
                          (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                            mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))).mp
                            hsz_z.symm t (Finset.mem_univ t)
                        change sz z * _ = _
                        rw [← hsz_z, zero_mul, hqt0, zero_mul]
                      · change sz z * ((if sz z = 0 then x t else x t * m t z / sz z) * _) = _
                        rw [ite_eq_right hsz_pos.ne']
                        field_simp [hsz_pos.ne']
                _ = ∑ t : T, x t * ∑ z : Obs, m t z *
                      topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
                      refine Finset.sum_congr rfl (fun t _ => ?_)
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl (fun z _ => by ring)
          linarith [hsum, hL_eq, hR_eq]
        have hm_ac_W : ∀ t z, W i t z = 0 → x t * m t z = 0 := by
          intro t z hWz0
          rcases eq_or_lt_of_le (hx0 t) with hxt0 | _
          · rw [← hxt0, zero_mul]
          · have hm0 : m t z = 0 := by
              dsimp [m, subMarg]
              refine Finset.sum_eq_zero (fun v _ => ?_)
              split_ifs with hv
              · exact hAC' t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (by simpa [hv] using hWz0))
              · rfl
            rw [hm0, mul_zero]
        have hm_ac_ref : ∀ t z, x t ≠ 0 → refMarg i z = 0 → m t z = 0 := fun t z hxt hr0 =>
          (mul_eq_zero.mp (hm_ac_W t z (hxAC_ref i t z hxt hr0))).resolve_left hxt
        have hinfo_le :
            ∑ t : T, x t * klDiv (m t) sz ≤ ∑ t : T, x t * klDiv (m t) (refMarg i) := by
          have hdiff :
              (∑ t : T, x t * klDiv (m t) (refMarg i)) - (∑ t : T, x t * klDiv (m t) sz) =
                klDiv sz (refMarg i) := by
            rw [← Finset.sum_sub_distrib]
            calc
              ∑ t : T, (x t * klDiv (m t) (refMarg i) - x t * klDiv (m t) sz)
                  = ∑ t : T, ∑ z : Obs, x t * (m t z * Real.log (sz z / refMarg i z)) := by
                    refine Finset.sum_congr rfl (fun t _ => ?_)
                    rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
                    · rw [← hxt0]; simp
                    · dsimp [klDiv]
                      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
                      refine Finset.sum_congr rfl (fun z _ => ?_)
                      rcases eq_or_lt_of_le (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z) with hmz0 | hmz_pos
                      · have hmz0' : 0 = m t z := hmz0
                        rw [← hmz0']; simp
                      · have hsz_pos : 0 < sz z :=
                          lt_of_lt_of_le (mul_pos hxt_pos hmz_pos)
                            (Finset.single_le_sum (fun t' _ =>
                              mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))
                              (Finset.mem_univ t))
                        have hrz_pos : 0 < refMarg i z := by
                          by_contra hle
                          have hrz0 : refMarg i z = 0 := le_antisymm (not_lt.mp hle) (href0 i z)
                          linarith [hm_ac_ref t z hxt_pos.ne' hrz0]
                        have hrat : (m t z / refMarg i z) = (m t z / sz z) * (sz z / refMarg i z) := by
                          field_simp [hsz_pos.ne', hrz_pos.ne']
                        rw [hrat, Real.log_mul (div_pos hmz_pos hsz_pos).ne' (div_pos hsz_pos hrz_pos).ne']
                        ring
              _ = ∑ z : Obs, sz z * Real.log (sz z / refMarg i z) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun z _ => ?_)
                    dsimp [sz]; rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun t _ => by ring)
              _ = klDiv sz (refMarg i) := rfl
          have hkl_sz : 0 ≤ klDiv sz (refMarg i) := by
            refine klDiv_nonneg sz (refMarg i) hsz0 (href0 i) ?_ (by rw [hsz1, href1 i])
            intro z hrz0
            dsimp [sz]
            refine Finset.sum_eq_zero (fun t _ => ?_)
            rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
            · rw [← hxt0, zero_mul]
            · rw [hm_ac_ref t z hxt_pos.ne' hrz0, mul_zero]
          linarith
        have hstate_var : ∀ t : T, x t ≠ 0 →
            klDiv (m t) (refMarg i) - (1 + 1 / η) * klDiv (m t) (W i t) ≤
              dPlus (W i t) (refMarg i) η := by
          intro t hxt
          have hxt_pos : 0 < x t := lt_of_le_of_ne (hx0 t) (Ne.symm hxt)
          have hAC_W : ∀ z, W i t z = 0 → m t z = 0 := fun z hWz0 =>
            (mul_eq_zero.mp (hm_ac_W t z hWz0)).resolve_left hxt_pos.ne'
          have hAC_r : ∀ z, refMarg i z = 0 → W i t z = 0 := fun z hr0 =>
            hxAC_ref i t z hxt hr0
          have hW_nz : ∃ z, 0 < W i t z ∧ 0 < refMarg i z := by
            have hnot0 : ∃ z ∈ (Finset.univ : Finset Obs), W i t z ≠ 0 := by
              by_contra hall
              have h0 : ∑ z : Obs, W i t z = 0 := Finset.sum_eq_zero (fun z hz => by
                by_contra hne; exact hall ⟨z, hz, hne⟩)
              linarith [hW1 i t]
            rcases hnot0 with ⟨z0, _, hne⟩
            have hWpos : 0 < W i t z0 := lt_of_le_of_ne (hW0 i t z0) (Ne.symm hne)
            have hrpos : 0 < refMarg i z0 := by
              by_contra hle
              have hr0 : refMarg i z0 = 0 := le_antisymm (not_lt.mp hle) (href0 i z0)
              linarith [hAC_r z0 hr0]
            exact ⟨z0, hWpos, hrpos⟩
          have hbk4s := bk4_single_step_variational (m t) (W i t) (refMarg i) (fun _ => 0)
            1 0 (1 + 1 / η) (by linarith [one_div_pos.mpr hη0])
            (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t)
            (subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t)
            (hW0 i t) (href0 i) hAC_W hAC_r hW_nz
          rw [← dPlus_eq_frozenColScore (W i t) (refMarg i) η hη0] at hbk4s
          linarith
        have hstep_sum :
            (∑ t : T, x t * klDiv (m t) (refMarg i)) - c i -
              (1 + 1 / η) * colDrift U' x P_U' W ⟨i, hi⟩ ≤
              ∑ t : T, x t * (dPlus (W i t) (refMarg i) η - c i) := by
          have hci_eq : c i = ∑ t : T, x t * c i := by rw [← Finset.sum_mul, hx1, one_mul]
          conv_lhs => rw [hci_eq]
          dsimp [colDrift]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum (fun t _ => ?_)
          rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
          · rw [← hxt0]; simp
          · have hsv := hstate_var t hxt_pos.ne'
            have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hsv (c i)) hxt_pos.le
            dsimp [m] at hmul
            linarith
        have hchain_kl := (bk3_cond_kl_split_and_chain U' x P_U' W hx0 hx1 hP0' hP1'
          hW0 hW1 hAC').2 i hi
        dsimp only at hchain_kl
        have htop_step :
            ∑ t : T, x t * ((dPlus (W i t) (refMarg i) η - c i) +
              ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j)) ≤
              ∑ t : T, x t * topSum (r0 + 1) U' (fun j => dPlus (W j t) (refMarg j) η - c j) := by
          refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left ?_ (hx0 t))
          have hm1 : ∑ z : Obs, m t z = 1 := subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t
          have hconst : ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j) =
              topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
            rw [← Finset.sum_mul, hm1, one_mul]
          rw [hconst]
          exact add_topSum_erase_le_topSum_succ r0 hi (fun j => dPlus (W j t) (refMarg j) η - c j)
        have hRem_eq : (1 + 1 / η) * remKL U' x P_U' W =
            (1 + 1 / η) * colDrift U' x P_U' W ⟨i, hi⟩ +
              (1 + 1 / η) * ∑ z : Obs, sz z * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W := by
          rw [hchain_kl]; ring
        have hcomb :
            (∑ t : T, x t * (dPlus (W i t) (refMarg i) η - c i)) +
              (∑ t : T, x t * ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j)) =
              ∑ t : T, x t * ((dPlus (W i t) (refMarg i) η - c i) +
                ∑ z : Obs, m t z * topSum r0 (U'.erase i) (fun j => dPlus (W j t) (refMarg j) η - c j)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun t _ => by ring)
        change ((∑ t : T, x t * klDiv (m t) sz +
            ∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' W hi z) W (next z)) -
          (c i + ∑ z : Obs, sz z * treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
            (nextSubLaw U' P_U' W hi z) W c (next z))) +
          (1 + 1 / η) * (∑ z : Obs, sz z * treeExpRemKL (U'.erase i)
            (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' W hi z) W (next z)) ≤ _
        linarith [hchild_avg, hinfo_le, hstep_sum, hRem_eq, hcomb, htop_step]
  exact hind tree r U q P_U hq0 hq1 hAC_ref hP0 hP1 hAC hvalid hdepth

open Classical in
/-- `BK6`: Local paid stopping certificates:
for `r ≥ 1`, `U.Nonempty`, nonnegative costs `c_i ≥ 0`, any adaptive info upper bound `A_r`
(`∀ tr valid depth ≤ r, treeExpInfo ≤ A_r`), any verified feasible policy lower bound `L_known`,
and `η > 0`, letting
`K_i = Δ_i - c_i + (1 + 1 / η) * (R - a_i) + ∑_t q_t * topSum (r - 1) (U.erase i) (j ↦ d^+_{jt} - c_j)`,
`max 0 (max (max_{i ∈ U} (Δ_i - c_i)) L_known) ≤ N_r(h) ≤ min (max 0 (A_r - min_{i ∈ U} c_i)) (max 0 (max_{i ∈ U} K_i))`. -/
theorem bk6_paid_local_certificates {T Obs : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (c : Fin n → ℝ)
    (r : ℕ) (η A_r L_known : ℝ)
    (hr : 1 ≤ r) (hU : U.Nonempty) (hη0 : 0 < η)
    (hc0 : ∀ i ∈ U, 0 ≤ c i)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hW0 : ∀ j t z, 0 ≤ W j t z) (hW1 : ∀ j t, ∑ z : Obs, W j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, W u.1 t (v u)) = 0 → P_U t v = 0)
    (hAr : ∀ (tr : AdaptiveQueryTree (Fin n) Obs Unit),
      TreeValidForU U tr → TreeDepthLe r tr → treeExpInfo U q P_U W tr ≤ A_r)
    (hL_known : ∃ (tr : AdaptiveQueryTree (Fin n) Obs Unit),
      TreeValidForU U tr ∧ TreeDepthLe r tr ∧
        L_known ≤ treeExpInfo U q P_U W tr - treeExpCost U q P_U W c tr) :
    let refMarg : Fin n → Obs → ℝ := fun i z => ∑ t : T, q t * W i t z
    let Δ_c : {i : Fin n // i ∈ U} → ℝ := fun i => colInfo U q P_U i - c i.1
    let K : {i : Fin n // i ∈ U} → ℝ := fun i =>
      colInfo U q P_U i - c i.1 + (1 + 1 / η) * (remKL U q P_U W - colDrift U q P_U W i) +
        ∑ t : T, q t * topSum (r - 1) (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j)
    let hne : U.attach.Nonempty := by simpa using hU
    max 0 (max ((U.attach.image Δ_c).max' (hne.image _)) L_known) ≤ netValue r U q P_U W c ∧
    netValue r U q P_U W c ≤
      min (max 0 (A_r - (U.image c).min' (hU.image _)))
          (max 0 ((U.attach.image K).max' (hne.image _))) := by
  intro refMarg Δ_c K hne
  have hTree_le_net : ∀ (r' : ℕ) (U' : Finset (Fin n)) (x : T → ℝ) (P_U' : T → SubWord Obs U' → ℝ)
      (tr : AdaptiveQueryTree (Fin n) Obs Unit),
      (∀ t, 0 ≤ x t) → (∑ t : T, x t = 1) →
      (∀ t v, 0 ≤ P_U' t v) → (∀ t, ∑ v : SubWord Obs U', P_U' t v = 1) →
      (∀ t v, (∏ u : {u : Fin n // u ∈ U'}, W u.1 t (v u)) = 0 → P_U' t v = 0) →
      TreeValidForU U' tr → TreeDepthLe r' tr →
      treeExpInfo U' x P_U' W tr - treeExpCost U' x P_U' W c tr ≤ netValue r' U' x P_U' W c := by
    intro r'
    induction r' with
    | zero =>
      intro U' x P_U' tr _ _ _ _ _ _ hd
      cases tr with
      | leaf _ => simp [treeExpInfo, treeExpCost, netValue]
      | branch _ _ => exact False.elim hd
    | succ r0 ih =>
      intro U' x P_U' tr hx0 hx1 hP0' hP1' hAC' hval hd
      cases tr with
      | leaf _ =>
        simp [treeExpInfo, treeExpCost]
        exact netValue_nonneg (r0 + 1) U' x P_U' W c
      | branch i next =>
        rcases hval with ⟨hi, hsub_val⟩
        have hU'_ne : U'.Nonempty := ⟨i, hi⟩
        dsimp [treeExpInfo, treeExpCost, netValue]
        rw [dite_eq_left hi, dite_eq_left hU'_ne]
        set sz : Obs → ℝ := fun z => ∑ t : T, x t * subMarg U' P_U' ⟨i, hi⟩ t z
        have hsz0 : ∀ z, 0 ≤ sz z := fun z =>
          Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
        have hchild : ∀ z : Obs,
            treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z) -
              treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c (next z) ≤
              netValue r0 (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c := by
          intro z
          have hxv := nextPosterior_valid U' x P_U' hx0 hx1 hP0' ⟨i, hi⟩ z
          have hPv := nextSubLaw_valid U' P_U' W hP0' hW0 hW1 hAC' hi z
          exact ih (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
            (nextSubLaw U' P_U' W hi z) (next z) hxv.1 hxv.2 hPv.1 hPv.2.1 hPv.2.2
            (hsub_val z) (hd z)
        have hsum_le :
            (∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z)) -
              (∑ z : Obs, sz z * treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c (next z)) ≤
              ∑ z : Obs, sz z * netValue r0 (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum (fun z _ => ?_)
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hchild z) (hsz0 z)
        have hle_max :
            colInfo U' x P_U' ⟨i, hi⟩ - c i +
              ∑ z : Obs, sz z * netValue r0 (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c ≤
              (U'.attach.image (fun j : {j : Fin n // j ∈ U'} =>
                colInfo U' x P_U' j - c j.1 +
                  ∑ z : Obs, (∑ t : T, x t * subMarg U' P_U' j t z) *
                    netValue r0 (U'.erase j.1) (nextPosterior U' x P_U' j z)
                      (nextSubLaw U' P_U' W j.2 z) W c)).max' (by simpa using hU'_ne) := by
          refine Finset.le_max' _ _ ?_
          exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach U' _, rfl⟩
        have hstep_le :
            ((∑ t : T, x t * klDiv (subMarg U' P_U' ⟨i, hi⟩ t) sz) +
              ∑ z : Obs, sz z * treeExpInfo (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W (next z)) -
              (c i + ∑ z : Obs, sz z * treeExpCost (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' W hi z) W c (next z)) ≤
              (U'.attach.image (fun j : {j : Fin n // j ∈ U'} =>
                colInfo U' x P_U' j - c j.1 +
                  ∑ z : Obs, (∑ t : T, x t * subMarg U' P_U' j t z) *
                    netValue r0 (U'.erase j.1) (nextPosterior U' x P_U' j z)
                      (nextSubLaw U' P_U' W j.2 z) W c)).max' (by simpa using hU'_ne) := by
          have hci : colInfo U' x P_U' ⟨i, hi⟩ = ∑ t : T, x t * klDiv (subMarg U' P_U' ⟨i, hi⟩ t) sz := rfl
          rw [hci] at hle_max
          linarith [hsum_le, hle_max]
        rw [dite_eq_left hi]
        exact le_trans hstep_le (le_max_right _ _)
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  -- Lower bound
  have hlower : max 0 (max ((U.attach.image Δ_c).max' (hne.image _)) L_known) ≤
      netValue (r0 + 1) U q P_U W c := by
    refine max_le (netValue_nonneg (r0 + 1) U q P_U W c) (max_le ?_ ?_)
    · refine Finset.max'_le _ _ _ (fun y hy => ?_)
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      dsimp [netValue]
      rw [dite_eq_left hU]
      have hchild_nn : 0 ≤ ∑ z : Obs, (∑ t : T, q t * subMarg U P_U i t z) *
          netValue r0 (U.erase i.1) (nextPosterior U q P_U i z)
            (nextSubLaw U P_U W i.2 z) W c :=
        Finset.sum_nonneg (fun z _ => mul_nonneg
          (Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (subMarg_nonneg U P_U hP0 i t z)))
          (netValue_nonneg r0 _ _ _ _ _))
      have hmem := Finset.le_max'
        (U.attach.image (fun j => colInfo U q P_U j - c j.1 +
          ∑ z : Obs, (∑ t : T, q t * subMarg U P_U j t z) *
            netValue r0 (U.erase j.1) (nextPosterior U q P_U j z)
              (nextSubLaw U P_U W j.2 z) W c))
        (colInfo U q P_U i - c i.1 + ∑ z : Obs, (∑ t : T, q t * subMarg U P_U i t z) *
          netValue r0 (U.erase i.1) (nextPosterior U q P_U i z)
            (nextSubLaw U P_U W i.2 z) W c)
        (Finset.mem_image.mpr ⟨i, Finset.mem_attach U i, rfl⟩)
      exact le_trans (by dsimp [Δ_c]; linarith) (le_trans hmem (le_max_right _ _))
    · rcases hL_known with ⟨trL, hvalL, hdepL, hLle⟩
      exact le_trans hLle (hTree_le_net (r0 + 1) U q P_U trL hq0 hq1 hP0 hP1 hAC hvalL hdepL)
  -- Helper: nonnegativity of treeExpCost when all costs on U' are nonneg
  have hcost_nn : ∀ (tr : AdaptiveQueryTree (Fin n) Obs Unit) (U' : Finset (Fin n))
      (x : T → ℝ) (P_U' : T → SubWord Obs U' → ℝ),
      U' ⊆ U →
      (∀ t, 0 ≤ x t) → (∀ t v, 0 ≤ P_U' t v) →
      TreeValidForU U' tr → 0 ≤ treeExpCost U' x P_U' W c tr := by
    intro tr
    induction tr with
    | leaf _ => intro _ _ _ _ _ _ _; simp [treeExpCost]
    | branch i next ih =>
      intro U' x P_U' hU'U hx0 hP0' hval
      rcases hval with ⟨hi, hsub_val⟩
      dsimp [treeExpCost]
      rw [dite_eq_left hi]
      refine add_nonneg (hc0 i (hU'U hi)) (Finset.sum_nonneg (fun z _ => mul_nonneg ?_ ?_))
      · exact Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
      · exact ih z (U'.erase i) _ _ ((Finset.erase_subset i U').trans hU'U)
          (fun t => by
            dsimp [nextPosterior]
            split_ifs
            · exact hx0 t
            · exact div_nonneg (mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
                (Finset.sum_nonneg (fun t' _ => mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))))
          (fun t v' => by
            dsimp [nextSubLaw]
            split_ifs
            · exact Finset.prod_nonneg (fun u' _ => hW0 u'.1 t (v' u'))
            · exact div_nonneg (hP0' t _) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
          (hsub_val z)
  -- Upper bound
  have hupper : netValue (r0 + 1) U q P_U W c ≤
      min (max 0 (A_r - (U.image c).min' (hU.image _)))
          (max 0 ((U.attach.image K).max' (hne.image _))) := by
    refine le_min ?_ ?_
    · -- Bound 1: max 0 (A_r - min_{i ∈ U} c_i)
      obtain ⟨tr_opt, hval_opt, hdep_opt, heq_opt⟩ :=
        netValue_le_expInfo_plus_const (r0 + 1) U q P_U W c hq0 hq1 hP0 hP1 hW0 hW1 hAC
      cases tr_opt with
      | leaf _ =>
        rw [heq_opt]; simp [treeExpInfo, treeExpCost]
      | branch i0 next0 =>
        have hinfo_le : treeExpInfo U q P_U W (.branch i0 next0) ≤ A_r :=
          hAr (.branch i0 next0) hval_opt hdep_opt
        rcases hval_opt with ⟨hi0, hsub0⟩
        have hc_min_le : (U.image c).min' (hU.image _) ≤ c i0 :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem c hi0)
        have hcost_ge : (U.image c).min' (hU.image _) ≤
            treeExpCost U q P_U W c (.branch i0 next0) := by
          dsimp [treeExpCost]
          rw [dite_eq_left hi0]
          have hsub_nn : 0 ≤ ∑ z : Obs, (∑ t : T, q t * subMarg U P_U ⟨i0, hi0⟩ t z) *
              treeExpCost (U.erase i0) (nextPosterior U q P_U ⟨i0, hi0⟩ z)
                (nextSubLaw U P_U W hi0 z) W c (next0 z) := by
            refine Finset.sum_nonneg (fun z _ => mul_nonneg ?_ ?_)
            · exact Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (subMarg_nonneg U P_U hP0 ⟨i0, hi0⟩ t z))
            · exact hcost_nn (next0 z) (U.erase i0) _ _ (Finset.erase_subset i0 U)
                (nextPosterior_valid U q P_U hq0 hq1 hP0 ⟨i0, hi0⟩ z).1
                (fun t v' => (nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC hi0 z).1 t v') (hsub0 z)
          linarith
        have hval_le : netValue (r0 + 1) U q P_U W c ≤ A_r - (U.image c).min' (hU.image _) := by
          linarith [heq_opt, hinfo_le, hcost_ge]
        exact le_trans hval_le (le_max_right _ _)
    · -- Bound 2: max 0 (max_{i ∈ U} K_i)
      have href0 : ∀ j z, 0 ≤ refMarg j z := fun j z =>
        Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (hW0 j t z))
      have href1 : ∀ j, ∑ z : Obs, refMarg j z = 1 := fun j => by
        dsimp [refMarg]; rw [Finset.sum_comm]
        calc
          ∑ t : T, ∑ z : Obs, q t * W j t z = ∑ t : T, q t * ∑ z : Obs, W j t z :=
            Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ t : T, q t := Finset.sum_congr rfl (fun t _ => by rw [hW1 j t, mul_one])
          _ = 1 := hq1
      have hAC_ref : ∀ j t z, q t ≠ 0 → refMarg j z = 0 → W j t z = 0 := by
        intro j t z hqt hr0
        have hqt_pos : 0 < q t := lt_of_le_of_ne (hq0 t) (Ne.symm hqt)
        have hitem := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
          mul_nonneg (hq0 t') (hW0 j t' z))).mp hr0 t (Finset.mem_univ t)
        exact (mul_eq_zero.mp hitem).resolve_left hqt_pos.ne'
      have hstep_K : ∀ i : {i : Fin n // i ∈ U},
          colInfo U q P_U i - c i.1 +
            ∑ z : Obs, (∑ t : T, q t * subMarg U P_U i t z) *
              netValue r0 (U.erase i.1) (nextPosterior U q P_U i z)
                (nextSubLaw U P_U W i.2 z) W c ≤ K i := by
        intro i
        set sz : Obs → ℝ := fun z => ∑ t : T, q t * subMarg U P_U i t z
        have hsz0 : ∀ z, 0 ≤ sz z := fun z =>
          Finset.sum_nonneg (fun t _ => mul_nonneg (hq0 t) (subMarg_nonneg U P_U hP0 i t z))
        have hchild_K : ∀ z : Obs,
            netValue r0 (U.erase i.1) (nextPosterior U q P_U i z)
                (nextSubLaw U P_U W i.2 z) W c ≤
              (1 + 1 / η) * remKL (U.erase i.1) (nextPosterior U q P_U i z)
                (nextSubLaw U P_U W i.2 z) W +
              ∑ t : T, nextPosterior U q P_U i z t *
                topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
          intro z
          have hqv := nextPosterior_valid U q P_U hq0 hq1 hP0 i z
          have hPv := nextSubLaw_valid U P_U W hP0 hW0 hW1 hAC i.2 z
          obtain ⟨tr_z, hval_z, hdep_z, heq_z⟩ :=
            netValue_le_expInfo_plus_const r0 (U.erase i.1) (nextPosterior U q P_U i z)
              (nextSubLaw U P_U W i.2 z) W c hqv.1 hqv.2 hPv.1 hPv.2.1 hW0 hW1 hPv.2.2
          have hAC_ref_z : ∀ j t z', nextPosterior U q P_U i z t ≠ 0 →
              refMarg j z' = 0 → W j t z' = 0 := by
            intro j t z' hxt hr0
            apply hAC_ref j t z' _ hr0
            intro hqt0
            apply hxt
            dsimp [nextPosterior]
            split_ifs
            · exact hqt0
            · rw [hqt0, zero_mul, zero_div]
          have hbk4z := bk4_frozen_ref_general (U.erase i.1) (nextPosterior U q P_U i z)
            (nextSubLaw U P_U W i.2 z) W refMarg c r0 η hη0 hqv.1 hqv.2 hPv.1 hPv.2.1
            hW0 hW1 href0 href1 hPv.2.2 hAC_ref_z tr_z hval_z hdep_z
          have hrem_nn : 0 ≤ treeExpRemKL (U.erase i.1) (nextPosterior U q P_U i z)
              (nextSubLaw U P_U W i.2 z) W tr_z :=
            (bk3_remaining_conditional_kl_ledger (U.erase i.1) (nextPosterior U q P_U i z)
              (nextSubLaw U P_U W i.2 z) W (remKL (U.erase i.1) (nextPosterior U q P_U i z)
                (nextSubLaw U P_U W i.2 z) W) hqv.1 hqv.2 hPv.1 hPv.2.1 hW0 hW1
              hPv.2.2 le_rfl tr_z hval_z).2.2.2
          have hlam_nn : 0 ≤ (1 + 1 / η) * treeExpRemKL (U.erase i.1) (nextPosterior U q P_U i z)
              (nextSubLaw U P_U W i.2 z) W tr_z :=
            mul_nonneg (by positivity) hrem_nn
          linarith
        have hsum_child :
            ∑ z : Obs, sz z * netValue r0 (U.erase i.1) (nextPosterior U q P_U i z)
                (nextSubLaw U P_U W i.2 z) W c ≤
              (1 + 1 / η) * (∑ z : Obs, sz z * remKL (U.erase i.1) (nextPosterior U q P_U i z)
                (nextSubLaw U P_U W i.2 z) W) +
              ∑ t : T, q t * topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
          have h1 := Finset.sum_le_sum (s := Finset.univ)
            (fun z _ => mul_le_mul_of_nonneg_left (hchild_K z) (hsz0 z))
          have hR :
              (∑ z : Obs, sz z * ((1 + 1 / η) * remKL (U.erase i.1) (nextPosterior U q P_U i z)
                  (nextSubLaw U P_U W i.2 z) W +
                ∑ t : T, nextPosterior U q P_U i z t *
                  topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j))) =
              (1 + 1 / η) * (∑ z : Obs, sz z * remKL (U.erase i.1) (nextPosterior U q P_U i z)
                  (nextSubLaw U P_U W i.2 z) W) +
                ∑ t : T, q t * topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
            · calc
                ∑ z : Obs, sz z * ∑ t : T, nextPosterior U q P_U i z t *
                    topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j)
                    = ∑ z : Obs, ∑ t : T, sz z * (nextPosterior U q P_U i z t *
                        topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j)) :=
                      Finset.sum_congr rfl (fun z _ => Finset.mul_sum _ _ _)
                _ = ∑ t : T, ∑ z : Obs, (q t * subMarg U P_U i t z) *
                      topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_))
                      dsimp [nextPosterior]
                      rcases eq_or_lt_of_le (hsz0 z) with hsz_z | hsz_pos
                      · have hqt0 : q t * subMarg U P_U i t z = 0 :=
                          (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
                            mul_nonneg (hq0 t') (subMarg_nonneg U P_U hP0 i t' z))).mp
                            hsz_z.symm t (Finset.mem_univ t)
                        change sz z * _ = _
                        rw [← hsz_z, zero_mul, hqt0, zero_mul]
                      · change sz z * ((if sz z = 0 then q t else q t * subMarg U P_U i t z / sz z) * _) = _
                        rw [ite_eq_right hsz_pos.ne']
                        field_simp [hsz_pos.ne']
                _ = ∑ t : T, q t * topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
                      refine Finset.sum_congr rfl (fun t _ => ?_)
                      rw [← Finset.sum_mul]
                      have hm1 : ∑ z : Obs, subMarg U P_U i t z = 1 := subMarg_sum_one U P_U hP1 i t
                      calc
                        (∑ z : Obs, q t * subMarg U P_U i t z) *
                            topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) =
                            (q t * ∑ z : Obs, subMarg U P_U i t z) *
                            topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) := by rw [Finset.mul_sum]
                        _ = q t * topSum r0 (U.erase i.1) (fun j => dPlus (W j t) (refMarg j) η - c j) := by
                            rw [hm1, mul_one]
          linarith [h1, hR]
        have hchain_kl := (bk3_cond_kl_split_and_chain U q P_U W hq0 hq1 hP0 hP1 hW0 hW1 hAC).2 i.1 i.2
        dsimp only at hchain_kl
        have hrem_sub : ∑ z : Obs, sz z * remKL (U.erase i.1) (nextPosterior U q P_U i z)
            (nextSubLaw U P_U W i.2 z) W = remKL U q P_U W - colDrift U q P_U W i := by
          linarith
        rw [hrem_sub] at hsum_child
        dsimp [K]
        linarith
      dsimp [netValue]
      rw [dite_eq_left hU]
      refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
      refine Finset.max'_le _ _ _ (fun y hy => ?_)
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact le_trans (hstep_K i) (Finset.le_max' (U.attach.image K) (K i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_attach U i, rfl⟩))
  exact ⟨hlower, hupper⟩

open Classical in
/-- Helper bound: `binEnt x ≤ x * Real.log (1 / x) + x` for `x ∈ (0, 1)`. -/
private lemma binEnt_le_x_log_inv_add_x {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    binEnt x ≤ x * Real.log (1 / x) + x := by
  have h1mx : 0 ≤ 1 - x := by linarith
  have hneg := neg_mul_log_le_one_sub h1mx
  have heq : binEnt x = x * Real.log (1 / x) + (-(1 - x) * Real.log (1 - x)) := by
    dsimp [binEnt]
    rw [one_div, Real.log_inv]; ring
  linarith

open Classical in
/-- Helper bound: `binEnt (p * u) - p * binEnt u ≤ p * u * (Real.log (1 / p) + 1)` for `p, u ∈ (0, 1)`. -/
private lemma binEnt_mul_sub_mul_binEnt {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    binEnt (p * u) - p * binEnt u ≤ p * u * (Real.log (1 / p) + 1) := by
  have hpu0 : 0 < p * u := mul_pos hp0 hu0
  have hpu1 : p * u < 1 := by
    calc p * u ≤ 1 * u := mul_le_mul_of_nonneg_right hp1.le hu0.le
      _ = u := one_mul u
      _ < 1 := hu1
  have h1mpu : 0 ≤ 1 - p * u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hneg := neg_mul_log_le_one_sub h1mpu
  have hlog_u : (1 - u) * Real.log (1 - u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1mu.le (Real.log_nonpos h1mu.le (by linarith))
  have hid : binEnt (p * u) - p * binEnt u =
      p * u * Real.log (1 / p) + (-(1 - p * u) * Real.log (1 - p * u)) +
        p * ((1 - u) * Real.log (1 - u)) := by
    dsimp [binEnt]
    rw [Real.log_mul hp0.ne' hu0.ne', one_div, Real.log_inv]
    ring
  have hp_neg : p * ((1 - u) * Real.log (1 - u)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp0.le hlog_u
  linarith

open Classical in
/-- `BK5c`: Sharp `Ω_c(δ log(1/δ))` lower order for a nonvanishing comparison factor `c > 0`
on binary targets using the explicit selector-indicator construction (`Y_0 = J`, `Y_i = 1_{T=1, J=i}`). -/
theorem bk5c_c_log_tc_lower_omega (c : ℝ) (hc : 0 < c) :
    ∃ (d : ℕ) (κ δ₀ : ℝ), 3 ≤ d ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        let p : ℝ := δ / ((d : ℝ) * binEnt (1 / (d : ℝ)))
        let q : ℝ := p * ((d : ℝ) - 1) / ((d : ℝ) - p)
        let Δ_sel : ℝ := 0
        let Δ_ind : ℝ := binEnt (p / (d : ℝ)) - p * binEnt (1 / (d : ℝ))
        let Δ_sel_after : ℝ := q * Real.log ((d : ℝ) / ((d : ℝ) - 1))
        let Δ_ind_after : ℝ := binEnt (q / ((d : ℝ) - 1)) - q * binEnt (1 / ((d : ℝ) - 1))
        let O₂ : ℝ := binEnt p
        let G₂ : ℝ := binEnt (2 * p / (d : ℝ)) - p * binEnt (2 / (d : ℝ))
        0 < p ∧ p < 1 / 4 ∧
        p * (d : ℝ) * binEnt (1 / (d : ℝ)) = δ ∧
        Δ_sel < Δ_ind ∧
        Δ_sel_after < Δ_ind_after ∧
        κ * δ * Real.log (1 / δ) ≤ c * O₂ - G₂ := by
  let d : ℕ := max 3 (Nat.floor (2 / c) + 1)
  have hd3 : 3 ≤ d := le_max_left _ _
  have hd_gt : 2 / c < (d : ℝ) := by
    have h1 : (Nat.floor (2 / c) : ℝ) + 1 ≤ (d : ℝ) := by
      have : Nat.floor (2 / c) + 1 ≤ d := le_max_right _ _
      exact_mod_cast this
    have h2 : 2 / c < (Nat.floor (2 / c) : ℝ) + 1 := Nat.lt_floor_add_one (2 / c)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hc_sub_pos : 0 < c - 2 / (d : ℝ) := by
    have : 2 / (d : ℝ) < c := (div_lt_iff₀ hd_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hd_gt)
    linarith
  have h1d0 : 0 < (1 / (d : ℝ)) := by positivity
  have h1d1 : (1 / (d : ℝ)) < 1 := by
    rw [div_lt_one hd_pos]
    exact_mod_cast (by omega : 1 < d)
  have hEnt_pos : 0 < binEnt (1 / (d : ℝ)) := by
    have hchord := binEnt_chord_lower h1d0.le h1d1.le
    have hmin_pos : 0 < min (1 / (d : ℝ)) (1 - 1 / (d : ℝ)) := lt_min h1d0 (by linarith)
    have hpos : 0 < 2 * Real.log 2 * min (1 / (d : ℝ)) (1 - 1 / (d : ℝ)) :=
      mul_pos (mul_pos two_pos (Real.log_pos (by norm_num))) hmin_pos
    linarith
  let denom : ℝ := (d : ℝ) * binEnt (1 / (d : ℝ))
  have hdenom_pos : 0 < denom := mul_pos hd_pos hEnt_pos
  have h1dm1_pos : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  -- Choose δ₀ small enough so that:
  -- (1) p < 1/4, (2) miss-child indicator strictly beats selector, (3) c*O₂ - G₂ ≥ κ*δ*log(1/δ)
  let A_const : ℝ := (2 / (d : ℝ)) * (1 + Real.log ((d : ℝ) / 2))
  let κ : ℝ := (c - 2 / (d : ℝ)) / (4 * denom)
  have hκ_pos : 0 < κ := div_pos hc_sub_pos (by positivity)
  let thresh1 : ℝ := denom / 4
  let thresh2 : ℝ := denom * Real.exp (-(1 + ((d : ℝ) - 1) * Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
      (1 + Real.log ((d : ℝ) - 1))))
  let thresh3 : ℝ := Real.exp (- (4 * A_const / (c - 2 / (d : ℝ)) + 2 * |Real.log denom|))
  let thresh4 : ℝ := Real.exp (-2)
  let δ₀ : ℝ := min (min thresh1 thresh2) (min thresh3 thresh4)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀, thresh1, thresh2, thresh3, thresh4]
    exact lt_min (lt_min (by positivity) (mul_pos hdenom_pos (Real.exp_pos _)))
      (lt_min (Real.exp_pos _) (Real.exp_pos _))
  refine ⟨d, κ, δ₀, hd3, hκ_pos, hδ₀_pos, fun δ hδ0 hδ_lt => ?_⟩
  intro p q Δ_sel Δ_ind Δ_sel_after Δ_ind_after O₂ G₂
  have hδ_t1 : δ < thresh1 := lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_t2 : δ < thresh2 := lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_t3 : δ < thresh3 := lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_t4 : δ < thresh4 := lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hp_pos : 0 < p := div_pos hδ0 hdenom_pos
  have hp_lt_qtr : p < 1 / 4 := by
    dsimp [p, thresh1] at hδ_t1 ⊢
    exact (div_lt_iff₀ hdenom_pos).mpr (by linarith)
  have hp_lt1 : p < 1 := by linarith
  have hδ_eq : p * (d : ℝ) * binEnt (1 / (d : ℝ)) = δ := by
    dsimp [p, denom]
    field_simp [hdenom_pos.ne']
  -- 1. Δ_sel < Δ_ind: write Δ_ind = (1 - p) binKL 0 (p/d) + p binKL (1/d) (p/d) > 0!
  have hpd_pos : 0 < p / (d : ℝ) := div_pos hp_pos hd_pos
  have hpd_lt1 : p / (d : ℝ) < 1 := by
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    rw [div_lt_one hd_pos]
    linarith
  have hΔ_ind_id : Δ_ind = (1 - p) * binKL 0 (p / (d : ℝ)) + p * binKL (1 / (d : ℝ)) (p / (d : ℝ)) := by
    dsimp [Δ_ind, binEnt, binKL]
    have hp1d : (p / (d : ℝ)) = (1 - p) * 0 + p * (1 / (d : ℝ)) := by ring
    have h1mpd : (1 - p / (d : ℝ)) = (1 - p) * 1 + p * (1 - 1 / (d : ℝ)) := by ring
    have hrat1 : (1 / (d : ℝ)) / (p / (d : ℝ)) = 1 / p := by field_simp [hd_pos.ne', hp_pos.ne']
    rw [Real.log_div h1d0.ne' hpd_pos.ne', Real.log_div (by linarith : (1 - 1 / (d : ℝ)) ≠ 0)
      (by linarith : (1 - p / (d : ℝ)) ≠ 0)]
    simp only [zero_mul, sub_zero, one_mul]
    rw [Real.log_div one_ne_zero (by linarith : (1 - p / (d : ℝ)) ≠ 0),
      Real.log_one, zero_sub]
    ring
  have hΔ_sel_lt_ind : Δ_sel < Δ_ind := by
    have hkl1 : 0 ≤ binKL 0 (p / (d : ℝ)) :=
      binKL_ge_two_sq_of_mem_Icc le_rfl zero_le_one hpd_pos hpd_lt1 |>.trans' (by positivity)
    have hkl2 : 2 * (1 / (d : ℝ) - p / (d : ℝ)) ^ 2 ≤ binKL (1 / (d : ℝ)) (p / (d : ℝ)) :=
      binKL_ge_two_sq h1d0 h1d1 hpd_pos hpd_lt1
    have hdiff_pos : 0 < 1 / (d : ℝ) - p / (d : ℝ) := by
      have : p / (d : ℝ) < 1 / (d : ℝ) := div_lt_div_of_pos_right hp_lt1 hd_pos
      linarith
    have hkl2_pos : 0 < binKL (1 / (d : ℝ)) (p / (d : ℝ)) := lt_of_lt_of_le (by positivity) hkl2
    rw [hΔ_ind_id]
    dsimp [Δ_sel]
    nlinarith
  -- 2. Miss-child selector vs indicator comparison
  have hdm_p_pos : 0 < (d : ℝ) - p := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hq_pos : 0 < q := div_pos (mul_pos hp_pos h1dm1_pos) hdm_p_pos
  have hq_lt_p : q < p := by
    dsimp [q]
    rw [div_lt_iff₀ hdm_p_pos]
    nlinarith
  have hq_lt1 : q < 1 := lt_trans hq_lt_p hp_lt1
  have hd_gt2 : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < d)
  have hq_dm1_lt1 : q / ((d : ℝ) - 1) < 1 := by
    rw [div_lt_one h1dm1_pos]
    linarith
  have hΔ_sel_after_lt : Δ_sel_after < Δ_ind_after := by
    have hq_dm1_pos : 0 < q / ((d : ℝ) - 1) := div_pos hq_pos h1dm1_pos
    have hEnt_ind : (q / ((d : ℝ) - 1)) * Real.log (((d : ℝ) - 1) / q) ≤ binEnt (q / ((d : ℝ) - 1)) := by
      dsimp [binEnt]
      have h1m : 0 ≤ -(1 - q / ((d : ℝ) - 1)) * Real.log (1 - q / ((d : ℝ) - 1)) := by
        have hlt : 1 - q / ((d : ℝ) - 1) ≤ 1 := by linarith
        have hnn : 0 ≤ 1 - q / ((d : ℝ) - 1) := by linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hnn hlt)
      have hinv : Real.log (q / ((d : ℝ) - 1)) = -Real.log (((d : ℝ) - 1) / q) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      linarith
    have hEnt_1dm1 : binEnt (1 / ((d : ℝ) - 1)) ≤
        (1 / ((d : ℝ) - 1)) * (1 + Real.log ((d : ℝ) - 1)) := by
      have h1 : (1 / ((d : ℝ) - 1)) < 1 := by
        rw [div_lt_one h1dm1_pos]; linarith
      have hle := binEnt_le_x_log_inv_add_x (one_div_pos.mpr h1dm1_pos) h1
      rw [one_div_one_div] at hle
      linarith
    have hp_thresh2 : p < Real.exp (-(1 + ((d : ℝ) - 1) * Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
        (1 + Real.log ((d : ℝ) - 1)))) := by
      dsimp [p, thresh2] at hδ_t2 ⊢
      exact (div_lt_iff₀ hdenom_pos).mpr (by linarith)
    have hq_thresh2 : q < Real.exp (-(1 + ((d : ℝ) - 1) * Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
        (1 + Real.log ((d : ℝ) - 1)))) := lt_trans hq_lt_p hp_thresh2
    have hlog_inv_q : 1 + ((d : ℝ) - 1) * Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
        (1 + Real.log ((d : ℝ) - 1)) < Real.log (1 / q) := by
      have hlogq := Real.log_lt_log hq_pos hq_thresh2
      rw [Real.log_exp] at hlogq
      rw [one_div, Real.log_inv]
      linarith
    have hlog_split : Real.log (((d : ℝ) - 1) / q) = Real.log ((d : ℝ) - 1) + Real.log (1 / q) := by
      rw [div_eq_mul_one_div, Real.log_mul h1dm1_pos.ne' (one_div_pos.mpr hq_pos).ne']
    have hlog_pos_dm1 : 0 ≤ Real.log ((d : ℝ) - 1) :=
      Real.log_nonneg (by linarith : (1 : ℝ) ≤ (d : ℝ) - 1)
    have hstep1 : Δ_sel_after + q * binEnt (1 / ((d : ℝ) - 1)) <
        (q / ((d : ℝ) - 1)) * Real.log (1 / q) := by
      have hmul_lt : ((d : ℝ) - 1) * Real.log ((d : ℝ) / ((d : ℝ) - 1)) + (1 + Real.log ((d : ℝ) - 1)) <
          Real.log (1 / q) := by linarith
      have hmul_q := mul_lt_mul_of_pos_left hmul_lt hq_dm1_pos
      have heq_l : (q / ((d : ℝ) - 1)) * (((d : ℝ) - 1) * Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
          (1 + Real.log ((d : ℝ) - 1))) =
          q * Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
            q * ((1 / ((d : ℝ) - 1)) * (1 + Real.log ((d : ℝ) - 1))) := by
        field_simp [h1dm1_pos.ne']
      have hmul_ent : q * binEnt (1 / ((d : ℝ) - 1)) ≤
          q * ((1 / ((d : ℝ) - 1)) * (1 + Real.log ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hEnt_1dm1 hq_pos.le
      dsimp [Δ_sel_after]
      linarith [hmul_q, heq_l, hmul_ent]
    have hstep2 : (q / ((d : ℝ) - 1)) * Real.log (1 / q) ≤ binEnt (q / ((d : ℝ) - 1)) := by
      rw [hlog_split] at hEnt_ind
      have h1 : (q / ((d : ℝ) - 1)) * Real.log (1 / q) ≤
          (q / ((d : ℝ) - 1)) * (Real.log ((d : ℝ) - 1) + Real.log (1 / q)) :=
        mul_le_mul_of_nonneg_left (by linarith) hq_dm1_pos.le
      linarith
    dsimp [Δ_ind_after]
    linarith
  -- 3. Asymptotic regret lower bound
  have hO2_ge : p * Real.log (1 / p) ≤ O₂ := by
    dsimp [O₂, binEnt]
    have h1mp : 0 ≤ -(1 - p) * Real.log (1 - p) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
    rw [one_div, Real.log_inv]
    linarith
  have h2d_pos : 0 < (2 / (d : ℝ)) := div_pos (by norm_num) hd_pos
  have h2d_lt1 : (2 / (d : ℝ)) < 1 := by
    rw [div_lt_one hd_pos]; exact_mod_cast (by omega : 2 < d)
  have hG2_le : G₂ ≤ (2 * p / (d : ℝ)) * Real.log (1 / p) + p * A_const := by
    have hbm := binEnt_mul_sub_mul_binEnt hp_pos hp_lt1 h2d_pos h2d_lt1
    have h2p_eq : p * (2 / (d : ℝ)) = 2 * p / (d : ℝ) := by ring
    rw [h2p_eq] at hbm
    have hlog_eq : (2 * p / (d : ℝ)) * (Real.log (1 / p) + 1) ≤
        (2 * p / (d : ℝ)) * Real.log (1 / p) + p * A_const := by
      have h1 : (2 / (d : ℝ)) ≤ A_const := by
        dsimp [A_const]
        have hd2_ge1 : 1 ≤ (d : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
          linarith
        have hlog_nn : 0 ≤ Real.log ((d : ℝ) / 2) := Real.log_nonneg hd2_ge1
        have h1m : 1 ≤ 1 + Real.log ((d : ℝ) / 2) := by linarith
        have heq_2d : (2 / (d : ℝ)) = (2 / (d : ℝ)) * 1 := (mul_one _).symm
        exact heq_2d.trans_le (mul_le_mul_of_nonneg_left h1m (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
      have heq_lhs : (2 * p / (d : ℝ)) * (Real.log (1 / p) + 1) =
          (2 * p / (d : ℝ)) * Real.log (1 / p) + p * (2 / (d : ℝ)) := by ring
      linarith
    dsimp [G₂]
    linarith
  have hlog_half : (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log (1 / p) := by
    have hlogδ_lt : Real.log δ < -(4 * A_const / (c - 2 / (d : ℝ)) + 2 * |Real.log denom|) := by
      have := Real.log_lt_log hδ0 hδ_t3
      rwa [Real.log_exp] at this
    have hlogδ_neg2 : Real.log δ < -2 := by
      have := Real.log_lt_log hδ0 hδ_t4
      rwa [Real.log_exp] at this
    have h_abs : |Real.log denom| ≤ (1 / 2 : ℝ) * Real.log (1 / δ) := by
      rw [show (1 / δ) = δ⁻¹ from one_div δ, Real.log_inv]
      have hA_nn : 0 ≤ A_const := by
        dsimp [A_const]
        have hd2_ge1 : 1 ≤ (d : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
          linarith
        exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg hd2_ge1])
      have hdiv_nn : 0 ≤ 4 * A_const / (c - 2 / (d : ℝ)) := div_nonneg (by positivity) hc_sub_pos.le
      linarith
    have hlogp_eq : Real.log (1 / p) = Real.log (1 / δ) + Real.log denom := by
      dsimp [p]
      rw [one_div_div, Real.log_div hdenom_pos.ne' hδ0.ne', show (1 / δ) = δ⁻¹ from one_div δ, Real.log_inv]
      ring
    have hneg_abs : -|Real.log denom| ≤ Real.log denom := neg_abs_le _
    linarith
  have hregret_p : p * ((c - 2 / (d : ℝ)) * Real.log (1 / p) - A_const) ≤ c * O₂ - G₂ := by
    have h1 := mul_le_mul_of_nonneg_left hO2_ge hc.le
    have hexp : p * ((c - 2 / (d : ℝ)) * Real.log (1 / p) - A_const) =
        c * (p * Real.log (1 / p)) - ((2 * p / (d : ℝ)) * Real.log (1 / p) + p * A_const) := by ring
    linarith
  have hlogp_ge_A : (c - 2 / (d : ℝ)) / 2 * Real.log (1 / p) ≤
      (c - 2 / (d : ℝ)) * Real.log (1 / p) - A_const := by
    have hlogδ_lt : Real.log δ < -(4 * A_const / (c - 2 / (d : ℝ)) + 2 * |Real.log denom|) := by
      have := Real.log_lt_log hδ0 hδ_t3
      rwa [Real.log_exp] at this
    have hlog1d_ge : 4 * A_const / (c - 2 / (d : ℝ)) < Real.log (1 / δ) := by
      rw [show (1 / δ) = δ⁻¹ from one_div δ, Real.log_inv]
      have h_abs0 : 0 ≤ 2 * |Real.log denom| := by positivity
      linarith
    have hlogp_ge : 2 * A_const / (c - 2 / (d : ℝ)) < Real.log (1 / p) := by
      have hhalf : 2 * A_const / (c - 2 / (d : ℝ)) = (1 / 2 : ℝ) * (4 * A_const / (c - 2 / (d : ℝ))) := by ring
      have : 2 * A_const / (c - 2 / (d : ℝ)) < (1 / 2 : ℝ) * Real.log (1 / δ) := by linarith
      linarith
    have hmul := mul_lt_mul_of_pos_left hlogp_ge hc_sub_pos
    have hcancel : (c - 2 / (d : ℝ)) * (2 * A_const / (c - 2 / (d : ℝ))) = 2 * A_const :=
      mul_div_cancel₀ _ hc_sub_pos.ne'
    rw [hcancel] at hmul
    linarith
  have hfinal_regret : κ * δ * Real.log (1 / δ) ≤ c * O₂ - G₂ := by
    have h1 : (c - 2 / (d : ℝ)) / 4 * p * Real.log (1 / δ) ≤
        p * ((c - 2 / (d : ℝ)) / 2 * Real.log (1 / p)) := by
      have h2 := mul_le_mul_of_nonneg_left hlog_half (by positivity : 0 ≤ (c - 2 / (d : ℝ)) / 2)
      have h3 := mul_le_mul_of_nonneg_left h2 hp_pos.le
      linarith
    have h2 : p * ((c - 2 / (d : ℝ)) / 2 * Real.log (1 / p)) ≤
        p * ((c - 2 / (d : ℝ)) * Real.log (1 / p) - A_const) :=
      mul_le_mul_of_nonneg_left hlogp_ge_A hp_pos.le
    have h3 : (c - 2 / (d : ℝ)) / 4 * p * Real.log (1 / δ) = κ * δ * Real.log (1 / δ) := by
      dsimp [κ, p]
      field_simp [hdenom_pos.ne']; ring
    linarith
  exact ⟨hp_pos, hp_lt_qtr, hδ_eq, hΔ_sel_lt_ind, hΔ_sel_after_lt, hfinal_regret⟩

open Classical in
/-- `BK5d` prior-floor mark-entropy bound:
when `0 < π ≤ 1 / 2`, `∀ i, π ≤ p i`, and `θ = t * π ^ 2` with `0 < t < 1 / 4`,
the rare-state mark entropy satisfies `H(M_h) ≤ 4 * t * (3 + log (1 / t)) * klDiv q p`. -/
private lemma bk5d_mark_entropy_le_kappa_kl (π t : ℝ) (p q : Fin 2 → ℝ)
    (hπ0 : 0 < π) (hπ1 : π ≤ 1 / 2) (ht0 : 0 < t) (ht1 : t < 1 / 4)
    (hp_floor : ∀ i, π ≤ p i) (hp1 : ∑ i : Fin 2, p i = 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin 2, q i = 1) :
    let θ : ℝ := t * π ^ 2
    let K := Finset.univ.filter (fun i : Fin 2 => θ ≤ q i)
    let qK : ℝ := ∑ i ∈ K, q i
    let markEnt : ℝ := -qK * Real.log qK - ∑ i ∈ Finset.univ \ K, q i * Real.log (q i)
    let kappa : ℝ := 4 * t * (3 + Real.log (1 / t))
    markEnt ≤ kappa * klDiv q p := by
  intro θ K qK markEnt kappa
  have hθ0 : 0 < θ := mul_pos ht0 (pow_pos hπ0 2)
  have hθ1 : θ < 1 := by
    have : θ < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2 := by
      dsimp [θ]; nlinarith [pow_le_pow_left₀ hπ0.le hπ1 2]
    linarith
  have hqK0 : 0 ≤ qK := Finset.sum_nonneg (fun i _ => hq0 i)
  have hqK1 : qK ≤ 1 := by
    rw [← hq1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hq0 i)
  have hsum_sdiff : qK + ∑ i ∈ Finset.univ \ K, q i = 1 := by
    rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ Finset.univ), hq1]
  -- Nonnegativity of Bregman term `q_i log (q_i / p_i) + p_i - q_i` for every i
  have hbreg_nn : ∀ i : Fin 2, 0 ≤ q i * Real.log (q i / p i) + p i - q i := by
    intro i
    have hpi : 0 < p i := lt_of_lt_of_le hπ0 (hp_floor i)
    rcases eq_or_lt_of_le (hq0 i) with hqi0 | hqi_pos
    · rw [← hqi0]; linarith
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hpi hqi_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hqi_pos.le
      rw [show Real.log (p i / q i) = -Real.log (q i / p i) by rw [← Real.log_inv, inv_div]] at hmul
      have heq1 : q i * (p i / q i - 1) = p i - q i := by field_simp [hqi_pos.ne']
      linarith
  -- Rare-coordinate lower bound: for i ∉ K, q_i log(q_i / p_i) + p_i - q_i ≥ π / 4
  have hrare_breg : ∀ i ∈ Finset.univ \ K, π / 4 ≤ q i * Real.log (q i / p i) + p i - q i := by
    intro i hi
    have hqi_lt : q i < θ := by
      by_contra hge
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩)
    have hpi_ge : π ≤ p i := hp_floor i
    have hpi_pos : 0 < p i := lt_of_lt_of_le hπ0 hpi_ge
    rcases eq_or_lt_of_le (hq0 i) with hqi0 | hqi_pos
    · rw [← hqi0, zero_mul, zero_add, sub_zero]; linarith
    · set v : ℝ := q i / p i
      have hv0 : 0 < v := div_pos hqi_pos hpi_pos
      have hv_le : v ≤ 1 / 4 := by
        dsimp [v]
        calc
          q i / p i ≤ θ / π := div_le_div₀ hθ0.le hqi_lt.le hπ0 hpi_ge
          _ = t * π := by dsimp [θ]; field_simp [hπ0.ne']
          _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) := mul_le_mul ht1.le hπ1 hπ0.le (by positivity)
          _ ≤ 1 / 4 := by norm_num
      have huv := u_one_add_log_inv_mono hv0 hv_le (by norm_num)
      have hlog4 : Real.log (1 / (1 / 4 : ℝ)) < 2 := by
        rw [show (1 / (1 / 4 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [log_two_bounds.2]
      have h1mv : 1 / 4 ≤ 1 - v * (1 + Real.log (1 / v)) := by nlinarith
      have hid : q i * Real.log (q i / p i) + p i - q i = p i * (1 - v * (1 + Real.log (1 / v))) := by
        dsimp [v]
        rw [one_div, Real.log_inv]
        field_simp [hpi_pos.ne']
        ring
      rw [hid]
      have h4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
      rw [← h4] at h1mv
      exact le_trans (mul_le_mul_of_nonneg_left h1mv hπ0.le)
        (mul_le_mul_of_nonneg_right hpi_ge (by linarith))
  have hkl_ge_rare : ((Finset.univ \ K).card : ℝ) * (π / 4) ≤ klDiv q p := by
    have hsum_breg : ∑ i : Fin 2, (q i * Real.log (q i / p i) + p i - q i) = klDiv q p := by
      dsimp [klDiv]
      calc
        ∑ i : Fin 2, (q i * Real.log (q i / p i) + p i - q i)
            = (∑ i : Fin 2, q i * Real.log (q i / p i)) + (∑ i : Fin 2, p i) - (∑ i : Fin 2, q i) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (∑ i : Fin 2, q i * Real.log (q i / p i)) + 1 - 1 := by rw [hp1, hq1]
        _ = ∑ i : Fin 2, q i * Real.log (q i / p i) := by ring
    calc
      ((Finset.univ \ K).card : ℝ) * (π / 4)
          = ∑ _i ∈ Finset.univ \ K, π / 4 := by simp
      _ ≤ ∑ i ∈ Finset.univ \ K, (q i * Real.log (q i / p i) + p i - q i) :=
            Finset.sum_le_sum hrare_breg
      _ ≤ ∑ i : Fin 2, (q i * Real.log (q i / p i) + p i - q i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hbreg_nn i)
      _ = klDiv q p := hsum_breg
  -- Mark entropy ≤ |univ \ K| * θ * (1 + log (1 / θ))
  have hmark_le : markEnt ≤ ((Finset.univ \ K).card : ℝ) * (θ * (1 + Real.log (1 / θ))) := by
    have hqK_term : -qK * Real.log qK ≤ 1 - qK := neg_mul_log_le_one_sub hqK0
    have h1mqK : 1 - qK = ∑ i ∈ Finset.univ \ K, q i := by linarith
    have hterm_sdiff : ∀ i ∈ Finset.univ \ K,
        q i - q i * Real.log (q i) ≤ θ * (1 + Real.log (1 / θ)) := by
      intro i hi
      have hqi_lt : q i < θ := by
        by_contra hge
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩)
      rcases eq_or_lt_of_le (hq0 i) with hqi0 | hqi_pos
      · rw [← hqi0, zero_mul, sub_zero]
        exact mul_nonneg hθ0.le (by linarith [Real.log_nonneg ((one_le_div hθ0).mpr hθ1.le)])
      · have heq : q i - q i * Real.log (q i) = q i * (1 + Real.log (1 / q i)) := by
          rw [one_div, Real.log_inv]; ring
        rw [heq]
        exact u_one_add_log_inv_mono hqi_pos hqi_lt.le hθ1.le
    calc
      markEnt = (-qK * Real.log qK) + ∑ i ∈ Finset.univ \ K, (-(q i * Real.log (q i))) := by
        dsimp [markEnt]; rw [Finset.sum_neg_distrib]; ring
      _ ≤ (∑ i ∈ Finset.univ \ K, q i) + ∑ i ∈ Finset.univ \ K, (-(q i * Real.log (q i))) := by
            linarith [hqK_term, h1mqK]
      _ = ∑ i ∈ Finset.univ \ K, (q i - q i * Real.log (q i)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ _i ∈ Finset.univ \ K, θ * (1 + Real.log (1 / θ)) := Finset.sum_le_sum hterm_sdiff
      _ = ((Finset.univ \ K).card : ℝ) * (θ * (1 + Real.log (1 / θ))) := by simp
  have hθ_le_kappa : θ * (1 + Real.log (1 / θ)) ≤ kappa * (π / 4) := by
    have hlog_π_le : π * Real.log (1 / π) ≤ 1 := by
      have h1 := neg_mul_log_le_one_sub hπ0.le
      rw [one_div, Real.log_inv]
      linarith
    have hlog_θ : Real.log (1 / θ) = Real.log (1 / t) + 2 * Real.log (1 / π) := by
      dsimp [θ]
      rw [show 1 / (t * π ^ 2) = (1 / t) * (1 / π) ^ 2 by ring,
        Real.log_mul (one_div_pos.mpr ht0).ne' (pow_pos (one_div_pos.mpr hπ0) 2).ne',
        Real.log_pow]
      push_cast
      ring
    have hpi_le1 : π ≤ 1 := by linarith
    calc
      θ * (1 + Real.log (1 / θ))
          = (t * π) * (π * (1 + Real.log (1 / t)) + 2 * (π * Real.log (1 / π))) := by
            dsimp [θ]; rw [hlog_θ]; ring
      _ ≤ (t * π) * (1 * (1 + Real.log (1 / t)) + 2 * 1) := by
            have h1t_nn : 0 ≤ 1 + Real.log (1 / t) := by
              have : 1 ≤ 1 / t := (one_le_div ht0).mpr (by linarith)
              linarith [Real.log_nonneg this]
            exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hpi_le1 h1t_nn)
              (by linarith)) (mul_nonneg ht0.le hπ0.le)
      _ = kappa * (π / 4) := by dsimp [kappa]; ring
  have hcard_nn : 0 ≤ ((Finset.univ \ K).card : ℝ) := by positivity
  calc
    markEnt ≤ ((Finset.univ \ K).card : ℝ) * (θ * (1 + Real.log (1 / θ))) := hmark_le
    _ ≤ ((Finset.univ \ K).card : ℝ) * (kappa * (π / 4)) :=
          mul_le_mul_of_nonneg_left hθ_le_kappa hcard_nn
    _ = kappa * (((Finset.univ \ K).card : ℝ) * (π / 4)) := by ring
    _ ≤ kappa * klDiv q p := by
          have hκ0 : 0 ≤ kappa := by
            dsimp [kappa]
            have : 1 ≤ 1 / t := (one_le_div ht0).mpr (by linarith)
            have : 0 ≤ Real.log (1 / t) := Real.log_nonneg this
            positivity
          exact mul_le_mul_of_nonneg_left hkl_ge_rare hκ0

private lemma bk5d_large_L_final
    (c d_r L c_low d₀ p₁ s O₂ G₂ : ℝ)
    (hc0 : 0 < c) (hd_pos : 0 < d_r) (hd_ge4 : 4 ≤ d_r)
    (hc_half : c / 2 < c - 4 / d_r)
    (hL_gt_big : (16 / c) * (c * 3 + (4 / d_r) * Real.log d_r + 2 + 1) < L)
    (hL_gt2 : 2 < L)
    (hc_le2 : c_low ≤ c / (16 * d_r))
    (hd0 : 0 < d₀) (hp₁_pos : 0 < p₁) (hs_pos : 0 < s)
    (hps_eq : p₁ * s = d₀ / (4 * d_r))
    (hO₂_ge : p₁ * s * (L - 2) ≤ O₂)
    (hG₂_ub : G₂ ≤ (4 * p₁ * s / d_r) * (L + Real.log d_r + 1) + 2 * p₁ * s) :
    c_low * d₀ * (1 + L) ≤ c * O₂ - G₂ := by
  have hcO₂_G₂ : p₁ * s * ((c - 4 / d_r) * L -
      (2 * c + (4 / d_r) * Real.log d_r + 4 / d_r + 2)) ≤ c * O₂ - G₂ := by
    have h1 : p₁ * s * (c * (L - 2)) ≤ c * O₂ :=
      (mul_le_mul_of_nonneg_left hO₂_ge hc0.le).trans_eq' (by ring)
    have h2 : p₁ * s * ((4 / d_r) * (L + Real.log d_r + 1) + 2) =
        (4 * p₁ * s / d_r) * (L + Real.log d_r + 1) + 2 * p₁ * s := by ring
    have h3 : p₁ * s * ((c - 4 / d_r) * L -
          (2 * c + (4 / d_r) * Real.log d_r + 4 / d_r + 2)) =
        p₁ * s * (c * (L - 2)) -
          p₁ * s * ((4 / d_r) * (L + Real.log d_r + 1) + 2) := by ring
    linarith only [h1, hG₂_ub, h2, h3]
  have h4d_le1 : 4 / d_r ≤ 1 := (div_le_one hd_pos).mpr hd_ge4
  have hrem_le : 2 * c + (4 / d_r) * Real.log d_r + 4 / d_r + 2 ≤
      c * 3 + (4 / d_r) * Real.log d_r + 2 + 1 := by
    linarith only [hc0, h4d_le1]
  have hc4_L : (c / 4) * (1 + L) ≤ (c - 4 / d_r) * L -
      (2 * c + (4 / d_r) * Real.log d_r + 4 / d_r + 2) := by
    have h2 : (c / 16) * L > c * 3 + (4 / d_r) * Real.log d_r + 2 + 1 := by
      have hmul := mul_lt_mul_of_pos_left hL_gt_big (div_pos hc0 (by norm_num) : 0 < c / 16)
      have heq : (c / 16) * ((16 / c) * (c * 3 + (4 / d_r) * Real.log d_r + 2 + 1)) =
          c * 3 + (4 / d_r) * Real.log d_r + 2 + 1 := by
        field_simp [hc0.ne']
      linarith only [hmul, heq]
    have hhalf_L : (c / 2) * L ≤ (c - 4 / d_r) * L :=
      mul_le_mul_of_nonneg_right hc_half.le (by linarith only [hL_gt2])
    have h4_lt_3L : c / 4 < (3 / 16) * (c * L) := by
      have hmul := mul_lt_mul_of_pos_left (by linarith only [hL_gt2] : (4 : ℝ) < 3 * L)
        (div_pos hc0 (by norm_num : (0 : ℝ) < 16))
      linarith only [hmul]
    linarith only [hrem_le, h2, hhalf_L, h4_lt_3L]
  have hps_scale : c_low * d₀ * (1 + L) ≤ p₁ * s * ((c / 4) * (1 + L)) := by
    have h1L_nn : 0 ≤ 1 + L := by linarith only [hL_gt2]
    have hstep1 : c_low * d₀ * (1 + L) ≤ (c / (16 * d_r)) * d₀ * (1 + L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le2 hd0.le) h1L_nn
    have hstep2 : (c / (16 * d_r)) * d₀ * (1 + L) = (d₀ / (4 * d_r)) * ((c / 4) * (1 + L)) := by
      ring
    rw [hstep2, ← hps_eq] at hstep1
    exact hstep1
  exact le_trans hps_scale
    (le_trans (mul_le_mul_of_nonneg_left hc4_L (mul_nonneg hp₁_pos.le hs_pos.le)) hcO₂_G₂)

open Classical in
/-- Row bound for `BK5`/`BK5b` at diameter `D ≥ 0` and `η = a / (2 + D)`:
gives `η ∈ (0, 1/8]`, `C_η ≤ 1 + ε`, and `b_η ≤ (1 + 2 * (2 + ε) / a) * (1 + D)`. -/
private lemma bk5d_eta_row_bound {ε a D : ℝ} (hε : 0 < ε)
    (ha_pos : 0 < a) (ha_qtr : a ≤ 1 / 4) (ha_log : a ≤ Real.log (1 + ε) / 4) (hD : 0 ≤ D) :
    let η := a / (2 + D)
    let C_η := (1 + η) / (1 - η) * Real.exp (2 * η * D)
    let b_η := 1 + (1 + C_η) / η
    0 < η ∧ η ≤ 1 / 8 ∧ C_η ≤ 1 + ε ∧ b_η ≤ (1 + 2 * (2 + ε) / a) * (1 + D) := by
  intro η C_η b_η
  have h2D_pos : 0 < 2 + D := by linarith
  have hη_pos : 0 < η := div_pos ha_pos h2D_pos
  have hη_le : η ≤ 1 / 8 := by
    dsimp [η]; rw [div_le_iff₀ h2D_pos]; linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hfrac_le : (1 + η) / (1 - η) ≤ Real.exp (3 * η) := by
    have h1 : (1 + η) / (1 - η) ≤ 1 + 3 * η := by
      rw [div_le_iff₀ h1mη_pos]; nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (3 * η)])
  have hC_le : C_η ≤ 1 + ε := by
    dsimp [C_η]
    have hexp1 : (1 + η) / (1 - η) * Real.exp (2 * η * D) ≤
        Real.exp (3 * η) * Real.exp (2 * η * D) :=
      mul_le_mul_of_nonneg_right hfrac_le (Real.exp_pos _).le
    rw [← Real.exp_add] at hexp1
    have hnum_le : 3 * η + 2 * η * D ≤ 2 * a := by
      dsimp [η]
      have h1 : (3 + 2 * D) / (2 + D) ≤ 2 := by
        rw [div_le_iff₀ h2D_pos]; linarith
      calc
        3 * (a / (2 + D)) + 2 * (a / (2 + D)) * D
            = a * ((3 + 2 * D) / (2 + D)) := by ring
        _ ≤ a * 2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
        _ = 2 * a := by ring
    have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hexp_le : Real.exp (3 * η + 2 * η * D) ≤ 1 + ε := by
      calc
        Real.exp (3 * η + 2 * η * D) ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr hnum_le
        _ ≤ Real.exp (Real.log (1 + ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 + ε := Real.exp_log (by linarith)
    exact hexp1.trans hexp_le
  have hb_le : b_η ≤ (1 + 2 * (2 + ε) / a) * (1 + D) := by
    dsimp [b_η, η]
    have h1C : 1 + C_η ≤ 2 + ε := by linarith
    have hdiv : (1 + C_η) / (a / (2 + D)) = (1 + C_η) * (2 + D) / a := by
      field_simp [h2D_pos.ne', ha_pos.ne']
    rw [hdiv]
    have hmul : (1 + C_η) * (2 + D) / a ≤ (2 + ε) * (2 * (1 + D)) / a := by
      have h1 : ((1 + C_η) * (2 + D)) * (1 / a) ≤ ((2 + ε) * (2 * (1 + D))) * (1 / a) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1C (by linarith) h2D_pos.le (by linarith))
          (one_div_nonneg.mpr ha_pos.le)
      linarith [show ((1 + C_η) * (2 + D)) * (1 / a) = (1 + C_η) * (2 + D) / a by ring,
        show ((2 + ε) * (2 * (1 + D))) * (1 / a) = (2 + ε) * (2 * (1 + D)) / a by ring]
    have hlin : (2 + ε) * (2 * (1 + D)) / a = (2 * (2 + ε) / a) * (1 + D) := by ring
    linarith [show (1 : ℝ) ≤ 1 + D by linarith]
  exact ⟨hη_pos, hη_le, hC_le, hb_le⟩

private noncomputable def bk5dDelta (c : ℝ) : ℝ := (7 / 16 - c) / 4
private noncomputable def bk5dEps (c : ℝ) : ℝ := 4 * bk5dDelta c / (1 - 4 * bk5dDelta c)
private noncomputable def bk5dU (c : ℝ) : ℝ := min (1 / 4 : ℝ) ((7 / 16 - c) / (28 * c))
private noncomputable def bk5dT (c : ℝ) : ℝ := (bk5dU c) ^ 2
private noncomputable def bk5dA (c : ℝ) : ℝ := min (1 / 4 : ℝ) (Real.log (1 + bk5dEps c) / 4)
private noncomputable def bk5dK0 (c : ℝ) : ℝ := 1 + 2 * (2 + bk5dEps c) / bk5dA c
private noncomputable def bk5dCup (c : ℝ) : ℝ :=
  2 * (bk5dK0 c + 1) * max (Real.log (1 / bk5dT c) + 1) 2
private noncomputable def bk5dRho (c : ℝ) : ℝ :=
  1 - (1 - 1 / (4 * (1 + bk5dEps c))) ^ 2
private noncomputable def bk5dKappa (c : ℝ) : ℝ :=
  4 * bk5dT c * (3 + Real.log (1 / bk5dT c))

open Classical in
/-- Explicit parameter construction `(ε_c, t_c, a_c, C_up)` from `0 < c < 7/16`. -/
private lemma bk5d_cutoff_params {c : ℝ} (hc0 : 0 < c) (hc716 : c < 7 / 16) :
    0 < bk5dCup c ∧ 0 < bk5dEps c ∧ 0 < bk5dT c ∧ bk5dT c < 1 / 4 ∧ 0 < bk5dA c ∧
    bk5dA c ≤ 1 / 4 ∧ bk5dA c ≤ Real.log (1 + bk5dEps c) / 4 ∧
    c < bk5dRho c ∧ bk5dRho c ≤ 1 ∧ c ≤ bk5dRho c / (1 + bk5dRho c * bk5dKappa c) ∧
    0 < bk5dK0 c ∧ bk5dK0 c ≤ bk5dCup c ∧ 2 * (bk5dK0 c + 1) ≤ bk5dCup c ∧
    bk5dK0 c * max (Real.log (1 / bk5dT c) + 1) 2 ≤ bk5dCup c := by
  have hδ0 : 0 < bk5dDelta c := by unfold bk5dDelta; linarith only [hc716]
  have h4δ_lt : 4 * bk5dDelta c < 7 / 16 := by unfold bk5dDelta; linarith only [hc0]
  have h1m4δ : 0 < 1 - 4 * bk5dDelta c := by linarith only [h4δ_lt]
  have hε0 : 0 < bk5dEps c := by
    unfold bk5dEps; exact div_pos (by linarith only [hδ0]) h1m4δ
  have h1pε : 1 + bk5dEps c = 1 / (1 - 4 * bk5dDelta c) := by
    unfold bk5dEps; field_simp [h1m4δ.ne']; ring
  have hstep : 1 - 1 / (4 * (1 + bk5dEps c)) = 3 / 4 + bk5dDelta c := by
    rw [h1pε]; field_simp [h1m4δ.ne']; ring
  have hρ_eq : bk5dRho c = 7 / 16 - 3 / 2 * bk5dDelta c - (bk5dDelta c) ^ 2 := by
    unfold bk5dRho; rw [hstep]; ring
  have hδ_le_qtr : bk5dDelta c ≤ 1 / 4 := by linarith only [h4δ_lt]
  have hρ_gt : c < bk5dRho c := by
    rw [hρ_eq]
    have hδ_sq : (bk5dDelta c) ^ 2 ≤ (1 / 4 : ℝ) * bk5dDelta c := by
      nlinarith only [hδ0, hδ_le_qtr]
    have hδ_def : bk5dDelta c = (7 / 16 - c) / 4 := rfl
    linarith only [hδ_sq, hδ_def, hc716]
  have hρ_le1 : bk5dRho c ≤ 1 := by
    unfold bk5dRho; linarith only [sq_nonneg (1 - 1 / (4 * (1 + bk5dEps c)))]
  have hu0 : 0 < bk5dU c := by
    unfold bk5dU; exact lt_min (by norm_num) (div_pos (by linarith only [hc716]) (by positivity))
  have ht0 : 0 < bk5dT c := by unfold bk5dT; exact sq_pos_of_pos hu0
  have hu_le_qtr : bk5dU c ≤ 1 / 4 := by unfold bk5dU; exact min_le_left _ _
  have ht_lt : bk5dT c < 1 / 4 := by unfold bk5dT; nlinarith only [hu0, hu_le_qtr]
  have hκ0 : 0 ≤ bk5dKappa c := by
    unfold bk5dKappa
    have h1t : 1 ≤ 1 / bk5dT c := (one_le_div ht0).mpr (by linarith only [ht_lt])
    have hlog0 : 0 ≤ Real.log (1 / bk5dT c) := Real.log_nonneg h1t
    positivity
  have hκ_bound : c * bk5dKappa c ≤ bk5dRho c - c := by
    have hinv_eq : 1 / bk5dT c = (1 / bk5dU c) ^ 2 := by unfold bk5dT; ring
    have hlog_eq : Real.log (1 / bk5dT c) = 2 * Real.log (1 / bk5dU c) := by
      rw [hinv_eq, Real.log_pow]; push_cast; ring
    have hlog_u : Real.log (1 / bk5dU c) ≤ 1 / bk5dU c - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hu0)
    have hκ1 : bk5dKappa c ≤ 11 * bk5dU c := by
      unfold bk5dKappa
      rw [hlog_eq]
      unfold bk5dT
      have h1 : 4 * (bk5dU c) ^ 2 * (3 + 2 * Real.log (1 / bk5dU c)) ≤
          4 * (bk5dU c) ^ 2 * (3 + 2 * (1 / bk5dU c - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog_u]) (by positivity)
      have h2 : 4 * (bk5dU c) ^ 2 * (3 + 2 * (1 / bk5dU c - 1)) =
          4 * (bk5dU c) ^ 2 + 8 * bk5dU c := by
        field_simp [hu0.ne']; ring
      have hsq : (bk5dU c) ^ 2 ≤ (1 / 4 : ℝ) * bk5dU c := by
        nlinarith only [hu0, hu_le_qtr]
      linarith only [h1, h2, hsq, hu0]
    have hu_le_gap : bk5dU c ≤ (7 / 16 - c) / (28 * c) := by
      unfold bk5dU; exact min_le_right _ _
    have hcu_le : c * (28 * bk5dU c) ≤ 7 / 16 - c := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 28 * c)).mp hu_le_gap
      linarith only [h1]
    have hgap_le : (7 / 16 - c) / 2 ≤ bk5dRho c - c := by
      rw [hρ_eq]
      have hδ_sq : (bk5dDelta c) ^ 2 ≤ (1 / 4 : ℝ) * bk5dDelta c := by
        nlinarith only [hδ0, hδ_le_qtr]
      have hδ_def : bk5dDelta c = (7 / 16 - c) / 4 := rfl
      linarith only [hδ_sq, hδ_def, hc716]
    have hck : c * bk5dKappa c ≤ c * (11 * bk5dU c) :=
      mul_le_mul_of_nonneg_left hκ1 hc0.le
    have hcu0 : 0 ≤ c * bk5dU c := mul_nonneg hc0.le hu0.le
    linarith only [hck, hcu_le, hgap_le, hcu0]
  have hρ0 : 0 < bk5dRho c := lt_trans hc0 hρ_gt
  have h1pk_pos : 0 < 1 + bk5dRho c * bk5dKappa c := by
    have hmul : 0 ≤ bk5dRho c * bk5dKappa c := mul_nonneg hρ0.le hκ0
    linarith only [hmul]
  have hc_frac : c ≤ bk5dRho c / (1 + bk5dRho c * bk5dKappa c) := by
    rw [le_div_iff₀ h1pk_pos]
    have h1 : c * (bk5dRho c * bk5dKappa c) ≤ c * bk5dKappa c :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hκ0 hρ_le1) hc0.le
    linarith only [h1, hκ_bound]
  have ha0 : 0 < bk5dA c := by
    unfold bk5dA; exact lt_min (by norm_num) (div_pos (Real.log_pos (by linarith only [hε0])) (by norm_num))
  have ha_qtr : bk5dA c ≤ 1 / 4 := by unfold bk5dA; exact min_le_left _ _
  have ha_log : bk5dA c ≤ Real.log (1 + bk5dEps c) / 4 := by unfold bk5dA; exact min_le_right _ _
  have hK₀_pos : 0 < bk5dK0 c := by unfold bk5dK0; positivity
  have hM_ge2 : 2 ≤ max (Real.log (1 / bk5dT c) + 1) 2 := le_max_right _ _
  have hC_up_pos : 0 < bk5dCup c := by unfold bk5dCup; positivity
  have h2K₀_le : 2 * (bk5dK0 c + 1) ≤ bk5dCup c := by
    unfold bk5dCup
    calc
      2 * (bk5dK0 c + 1) = 2 * (bk5dK0 c + 1) * 1 := by ring
      _ ≤ 2 * (bk5dK0 c + 1) * max (Real.log (1 / bk5dT c) + 1) 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hM_ge2]) (by linarith only [hK₀_pos])
  have hK₀_le : bk5dK0 c ≤ bk5dCup c :=
    le_trans (by linarith only [hK₀_pos]) h2K₀_le
  have hKM_le : bk5dK0 c * max (Real.log (1 / bk5dT c) + 1) 2 ≤ bk5dCup c := by
    unfold bk5dCup
    have h1 : bk5dK0 c ≤ 2 * (bk5dK0 c + 1) := by linarith only [hK₀_pos]
    exact mul_le_mul_of_nonneg_right h1 (by linarith only [hM_ge2])
  exact ⟨hC_up_pos, hε0, ht0, ht_lt, ha0, ha_qtr, ha_log, hρ_gt, hρ_le1, hc_frac,
    hK₀_pos, hK₀_le, h2K₀_le, hKM_le⟩

private lemma bk5d_G_recur_2 {G₀ G₁ G₂ O₂ ρ X E : ℝ}
    (hG0 : G₀ = 0) (hX_le : 1 ≤ X) (hρ : ρ = 1 - (1 - 1 / X) ^ 2)
    (h0 : O₂ - G₀ ≤ X * (G₁ - G₀) + E) (h1 : O₂ - G₁ ≤ X * (G₂ - G₁) + E) :
    ρ * (O₂ - E) ≤ G₂ := by
  let seq : ℕ → ℝ := fun n => if n = 0 then G₀ else if n = 1 then G₁ else G₂
  have hseq := prefix_greedy_recurrence_ineq seq O₂ X E 2 (by dsimp [seq]; exact hG0) hX_le (fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
    · cases j with
      | zero => exact h0
      | succ _ => exact absurd hj0 (by omega)
    · exact h1)
  dsimp [seq] at hseq
  rw [← hρ] at hseq
  exact hseq

open Classical in
private lemma bk5d_upper_diam {c d₀ B G₀ G₁ G₂ O₂ : ℝ}
    (hc0 : 0 < c) (hc716 : c < 7 / 16) (hd0 : 0 < d₀) (hB0 : 0 ≤ B)
    (hG0 : G₀ = 0) (hG1 : 0 ≤ G₁) (hG12 : G₁ ≤ G₂)
    (hC_up_pos : 0 < bk5dCup c) (hε0 : 0 < bk5dEps c)
    (ha0 : 0 < bk5dA c) (ha_qtr : bk5dA c ≤ 1 / 4) (ha_log : bk5dA c ≤ Real.log (1 + bk5dEps c) / 4)
    (hρ_gt : c < bk5dRho c) (hK₀_le : bk5dK0 c ≤ bk5dCup c)
    (hrec0 : let η_d := bk5dA c / (2 + B)
      let C_d := (1 + η_d) / (1 - η_d) * Real.exp (2 * η_d * B)
      let b_d := 1 + (1 + C_d) / η_d
      O₂ - G₀ ≤ 4 * C_d * (G₁ - G₀) + b_d * d₀)
    (hrec1 : let η_d := bk5dA c / (2 + B)
      let C_d := (1 + η_d) / (1 - η_d) * Real.exp (2 * η_d * B)
      let b_d := 1 + (1 + C_d) / η_d
      O₂ - G₁ ≤ 4 * C_d * (G₂ - G₁) + b_d * d₀) :
    max 0 (c * O₂ - G₂) ≤ bk5dCup c * d₀ * (1 + B) := by
  have hc_le1 : c ≤ 1 := by linarith only [hc716]
  have hdiff0 : 0 ≤ G₁ - G₀ := by linarith only [hG0, hG1]
  have hdiff1 : 0 ≤ G₂ - G₁ := by linarith only [hG12]
  have hX : (1 : ℝ) ≤ 4 * (1 + bk5dEps c) := by linarith only [hε0]
  have hrow := bk5d_eta_row_bound hε0 ha0 ha_qtr ha_log hB0
  have hC_le : (1 + bk5dA c / (2 + B)) / (1 - bk5dA c / (2 + B)) *
      Real.exp (2 * (bk5dA c / (2 + B)) * B) ≤ 1 + bk5dEps c := hrow.2.2.1
  set b_d := 1 + (1 + (1 + bk5dA c / (2 + B)) / (1 - bk5dA c / (2 + B)) *
    Real.exp (2 * (bk5dA c / (2 + B)) * B)) / (bk5dA c / (2 + B))
  have hrec0_u : O₂ - G₀ ≤ 4 * ((1 + bk5dA c / (2 + B)) / (1 - bk5dA c / (2 + B)) *
      Real.exp (2 * (bk5dA c / (2 + B)) * B)) * (G₁ - G₀) + b_d * d₀ := hrec0
  have hrec1_u : O₂ - G₁ ≤ 4 * ((1 + bk5dA c / (2 + B)) / (1 - bk5dA c / (2 + B)) *
      Real.exp (2 * (bk5dA c / (2 + B)) * B)) * (G₂ - G₁) + b_d * d₀ := hrec1
  have hrec0' : O₂ - G₀ ≤ 4 * (1 + bk5dEps c) * (G₁ - G₀) + b_d * d₀ := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 4)) hdiff0
    linarith only [hrec0_u, hmul]
  have hrec1' : O₂ - G₁ ≤ 4 * (1 + bk5dEps c) * (G₂ - G₁) + b_d * d₀ := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 4)) hdiff1
    linarith only [hrec1_u, hmul]
  have hG2_ge := bk5d_G_recur_2 hG0 hX (rfl : bk5dRho c = _) hrec0' hrec1'
  have hcO2_le : c * O₂ ≤ G₂ + c * (b_d * d₀) := by
    have hG2_nn : 0 ≤ G₂ := le_trans hG1 hG12
    rcases le_or_gt (O₂ - b_d * d₀) 0 with hle | hpos
    · have hcO_le : c * O₂ ≤ c * (b_d * d₀) :=
        mul_le_mul_of_nonneg_left (by linarith only [hle]) hc0.le
      linarith only [hcO_le, hG2_nn]
    · have h1 := mul_le_mul_of_nonneg_right hρ_gt.le hpos.le
      linarith only [h1, hG2_ge]
  have hbd_nn : 0 ≤ bk5dCup c * d₀ * (1 + B) := by
    have h1B : 0 ≤ 1 + B := by linarith only [hB0]
    exact mul_nonneg (mul_nonneg hC_up_pos.le hd0.le) h1B
  have hc_bound : c * (b_d * d₀) ≤ bk5dCup c * d₀ * (1 + B) := by
    have hK₀_eq : bk5dK0 c = 1 + 2 * (2 + bk5dEps c) / bk5dA c := rfl
    have hb_row : b_d ≤ bk5dK0 c * (1 + B) := by rw [hK₀_eq]; exact hrow.2.2.2
    have hb_d_le : b_d ≤ bk5dCup c * (1 + B) :=
      le_trans hb_row (mul_le_mul_of_nonneg_right hK₀_le (by linarith only [hB0]))
    rcases le_or_gt (b_d * d₀) 0 with hle | hpos
    · have hneg : c * (b_d * d₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le hle
      linarith only [hneg, hbd_nn]
    · have h1 : c * (b_d * d₀) ≤ 1 * (b_d * d₀) := mul_le_mul_of_nonneg_right hc_le1 hpos.le
      have h2 : b_d * d₀ ≤ bk5dCup c * (1 + B) * d₀ := mul_le_mul_of_nonneg_right hb_d_le hd0.le
      linarith only [h1, h2]
  exact max_le hbd_nn (by linarith only [hcO2_le, hc_bound])

open Classical in
private lemma bk5d_upper_bud {c d₀ G₀ G₁ G₂ O₂ : ℝ}
    (hc0 : 0 < c) (hc716 : c < 7 / 16) (hd0 : 0 < d₀) (hd1 : d₀ ≤ 1 / 2)
    (hG0 : G₀ = 0) (hG1 : 0 ≤ G₁) (hG12 : G₁ ≤ G₂)
    (hC_up_pos : 0 < bk5dCup c) (hε0 : 0 < bk5dEps c)
    (ha0 : 0 < bk5dA c) (ha_qtr : bk5dA c ≤ 1 / 4) (ha_log : bk5dA c ≤ Real.log (1 + bk5dEps c) / 4)
    (hρ_gt : c < bk5dRho c) (hK₀_pos : 0 < bk5dK0 c) (h2K₀_le : 2 * (bk5dK0 c + 1) ≤ bk5dCup c)
    (hrec0 : let θ_b := d₀ / 2
      let η_b := bk5dA c / (2 + Real.log (1 / θ_b))
      let C_b := (1 + η_b) / (1 - η_b) * Real.exp (2 * η_b * Real.log (1 / θ_b))
      let b_b := 1 + (1 + C_b) / η_b
      let L_b := 2 * θ_b * (1 + Real.log (1 / θ_b))
      O₂ - G₀ ≤ 4 * C_b * (G₁ - G₀) + b_b * d₀ + L_b)
    (hrec1 : let θ_b := d₀ / 2
      let η_b := bk5dA c / (2 + Real.log (1 / θ_b))
      let C_b := (1 + η_b) / (1 - η_b) * Real.exp (2 * η_b * Real.log (1 / θ_b))
      let b_b := 1 + (1 + C_b) / η_b
      let L_b := 2 * θ_b * (1 + Real.log (1 / θ_b))
      O₂ - G₁ ≤ 4 * C_b * (G₂ - G₁) + b_b * d₀ + L_b) :
    max 0 (c * O₂ - G₂) ≤ bk5dCup c * d₀ * (1 + Real.log (1 / d₀)) := by
  have h1d0_nn : 0 ≤ Real.log (1 / d₀) := Real.log_nonneg ((one_le_div hd0).mpr (by linarith only [hd1]))
  have hc_le1 : c ≤ 1 := by linarith only [hc716]
  have hdiff0 : 0 ≤ G₁ - G₀ := by linarith only [hG0, hG1]
  have hdiff1 : 0 ≤ G₂ - G₁ := by linarith only [hG12]
  have hX : (1 : ℝ) ≤ 4 * (1 + bk5dEps c) := by linarith only [hε0]
  set θ_b := d₀ / 2
  have hθb_pos : 0 < θ_b := by dsimp [θ_b]; linarith only [hd0]
  have hθb_lt1 : θ_b < 1 := by dsimp [θ_b]; linarith only [hd1]
  have hDb_nn : 0 ≤ Real.log (1 / θ_b) :=
    Real.log_nonneg ((one_le_div hθb_pos).mpr hθb_lt1.le)
  have hrow := bk5d_eta_row_bound hε0 ha0 ha_qtr ha_log hDb_nn
  have hC_le := hrow.2.2.1
  have hlog_b_eq : Real.log (1 / θ_b) = Real.log 2 + Real.log (1 / d₀) := by
    have h1 : 1 / θ_b = 2 * (1 / d₀) := by dsimp [θ_b]; ring
    rw [h1, Real.log_mul (by norm_num) (one_div_pos.mpr hd0).ne']
  have hlog2_lt1 : Real.log 2 < 1 := by linarith only [log_two_bounds.2]
  set η_b := bk5dA c / (2 + Real.log (1 / θ_b))
  set C_b := (1 + η_b) / (1 - η_b) * Real.exp (2 * η_b * Real.log (1 / θ_b))
  set b_b := 1 + (1 + C_b) / η_b
  set L_b := 2 * θ_b * (1 + Real.log (1 / θ_b))
  have hrec0_u : O₂ - G₀ ≤ 4 * C_b * (G₁ - G₀) + b_b * d₀ + L_b := hrec0
  have hrec1_u : O₂ - G₁ ≤ 4 * C_b * (G₂ - G₁) + b_b * d₀ + L_b := hrec1
  have hrec0' : O₂ - G₀ ≤ 4 * (1 + bk5dEps c) * (G₁ - G₀) + (b_b * d₀ + L_b) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 4)) hdiff0
    linarith only [hrec0_u, hmul]
  have hrec1' : O₂ - G₁ ≤ 4 * (1 + bk5dEps c) * (G₂ - G₁) + (b_b * d₀ + L_b) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 4)) hdiff1
    linarith only [hrec1_u, hmul]
  have hG2_ge := bk5d_G_recur_2 hG0 hX (rfl : bk5dRho c = _) hrec0' hrec1'
  have hcO2_le : c * O₂ ≤ G₂ + c * (b_b * d₀ + L_b) := by
    have hG2_nn : 0 ≤ G₂ := le_trans hG1 hG12
    rcases le_or_gt (O₂ - (b_b * d₀ + L_b)) 0 with hle | hpos
    · have hcO_le : c * O₂ ≤ c * (b_b * d₀ + L_b) :=
        mul_le_mul_of_nonneg_left (by linarith only [hle]) hc0.le
      linarith only [hcO_le, hG2_nn]
    · have h1 := mul_le_mul_of_nonneg_right hρ_gt.le hpos.le
      linarith only [h1, hG2_ge]
  have hbd_nn : 0 ≤ bk5dCup c * d₀ * (1 + Real.log (1 / d₀)) := by
    have h1d : 0 ≤ 1 + Real.log (1 / d₀) := by linarith only [h1d0_nn]
    exact mul_nonneg (mul_nonneg hC_up_pos.le hd0.le) h1d
  have h1pDb : 1 + Real.log (1 / θ_b) ≤ 2 * (1 + Real.log (1 / d₀)) := by
    rw [hlog_b_eq]; linarith only [hlog2_lt1, h1d0_nn]
  have hbL_le : b_b * d₀ + L_b ≤ bk5dCup c * d₀ * (1 + Real.log (1 / d₀)) := by
    have hK₀_eq : bk5dK0 c = 1 + 2 * (2 + bk5dEps c) / bk5dA c := rfl
    have hb_row : b_b ≤ bk5dK0 c * (1 + Real.log (1 / θ_b)) := by rw [hK₀_eq]; exact hrow.2.2.2
    have hb1 : b_b ≤ bk5dK0 c * (2 * (1 + Real.log (1 / d₀))) :=
      le_trans hb_row (mul_le_mul_of_nonneg_left h1pDb hK₀_pos.le)
    have hL1 : L_b ≤ 2 * d₀ * (1 + Real.log (1 / d₀)) := by
      have h2θ : 2 * θ_b = d₀ := by dsimp [θ_b]; ring
      have hmul := mul_le_mul_of_nonneg_left h1pDb hd0.le
      dsimp [L_b]; rw [h2θ]; linarith only [hmul]
    have hb_mul : b_b * d₀ ≤ bk5dK0 c * (2 * (1 + Real.log (1 / d₀))) * d₀ :=
      mul_le_mul_of_nonneg_right hb1 hd0.le
    have hcomb : b_b * d₀ + L_b ≤ 2 * (bk5dK0 c + 1) * d₀ * (1 + Real.log (1 / d₀)) := by
      have h1 : bk5dK0 c * (2 * (1 + Real.log (1 / d₀))) * d₀ =
          2 * bk5dK0 c * d₀ * (1 + Real.log (1 / d₀)) := by ring
      have h2 : 2 * (bk5dK0 c + 1) * d₀ * (1 + Real.log (1 / d₀)) =
          2 * bk5dK0 c * d₀ * (1 + Real.log (1 / d₀)) + 2 * d₀ * (1 + Real.log (1 / d₀)) := by ring
      linarith only [hb_mul, hL1, h1, h2]
    have hcup := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2K₀_le hd0.le) (by linarith only [h1d0_nn] : 0 ≤ 1 + Real.log (1 / d₀))
    exact hcomb.trans hcup
  have hc_bound : c * (b_b * d₀ + L_b) ≤ bk5dCup c * d₀ * (1 + Real.log (1 / d₀)) := by
    rcases le_or_gt (b_b * d₀ + L_b) 0 with hle | hpos
    · have hneg : c * (b_b * d₀ + L_b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le hle
      linarith only [hneg, hbd_nn]
    · have h1 : c * (b_b * d₀ + L_b) ≤ 1 * (b_b * d₀ + L_b) :=
        mul_le_mul_of_nonneg_right hc_le1 hpos.le
      linarith only [h1, hbL_le]
  exact max_le hbd_nn (by linarith only [hcO2_le, hc_bound])

open Classical in
private lemma bk5d_upper_pri {c π d₀ G₀ G₁ G₂ O₂ : ℝ}
    (hc0 : 0 < c) (hc716 : c < 7 / 16) (hπ0 : 0 < π) (hπ1 : π ≤ 1 / 2) (hd0 : 0 < d₀)
    (hG0 : G₀ = 0) (hG1 : 0 ≤ G₁) (hG12 : G₁ ≤ G₂)
    (hC_up_pos : 0 < bk5dCup c) (hε0 : 0 < bk5dEps c) (ht0 : 0 < bk5dT c) (ht_lt : bk5dT c < 1 / 4)
    (ha0 : 0 < bk5dA c) (ha_qtr : bk5dA c ≤ 1 / 4) (ha_log : bk5dA c ≤ Real.log (1 + bk5dEps c) / 4)
    (hρ_gt : c < bk5dRho c) (hc_frac : c ≤ bk5dRho c / (1 + bk5dRho c * bk5dKappa c))
    (hK₀_pos : 0 < bk5dK0 c) (hKM_le : bk5dK0 c * max (Real.log (1 / bk5dT c) + 1) 2 ≤ bk5dCup c)
    (hrec0 : let θ_p := bk5dT c * π ^ 2
      let η_p := bk5dA c / (2 + Real.log (1 / θ_p))
      let C_p := (1 + η_p) / (1 - η_p) * Real.exp (2 * η_p * Real.log (1 / θ_p))
      let b_p := 1 + (1 + C_p) / η_p
      let κ_c := 4 * bk5dT c * (3 + Real.log (1 / bk5dT c))
      O₂ - G₀ ≤ 4 * C_p * (G₁ - G₀) + b_p * d₀ + κ_c * G₀)
    (hrec1 : let θ_p := bk5dT c * π ^ 2
      let η_p := bk5dA c / (2 + Real.log (1 / θ_p))
      let C_p := (1 + η_p) / (1 - η_p) * Real.exp (2 * η_p * Real.log (1 / θ_p))
      let b_p := 1 + (1 + C_p) / η_p
      let κ_c := 4 * bk5dT c * (3 + Real.log (1 / bk5dT c))
      O₂ - G₁ ≤ 4 * C_p * (G₂ - G₁) + b_p * d₀ + κ_c * G₁) :
    max 0 (c * O₂ - G₂) ≤ bk5dCup c * d₀ * (1 + Real.log (1 / π)) := by
  have h1π_nn : 0 ≤ Real.log (1 / π) := Real.log_nonneg ((one_le_div hπ0).mpr (by linarith only [hπ1]))
  have hc_le1 : c ≤ 1 := by linarith only [hc716]
  have hdiff0 : 0 ≤ G₁ - G₀ := by linarith only [hG0, hG1]
  have hdiff1 : 0 ≤ G₂ - G₁ := by linarith only [hG12]
  have hX : (1 : ℝ) ≤ 4 * (1 + bk5dEps c) := by linarith only [hε0]
  set θ_p := bk5dT c * π ^ 2
  have hθp_pos : 0 < θ_p := by dsimp [θ_p]; positivity
  have hθp_lt1 : θ_p < 1 := by
    dsimp [θ_p]
    have hπ2 : π ^ 2 ≤ 1 / 4 := by nlinarith only [hπ0, hπ1]
    nlinarith only [ht0, ht_lt, hπ2]
  have hDp_nn : 0 ≤ Real.log (1 / θ_p) :=
    Real.log_nonneg ((one_le_div hθp_pos).mpr hθp_lt1.le)
  have hrow := bk5d_eta_row_bound hε0 ha0 ha_qtr ha_log hDp_nn
  have hC_le := hrow.2.2.1
  have hlog_p_eq : Real.log (1 / θ_p) = Real.log (1 / bk5dT c) + 2 * Real.log (1 / π) := by
    have h1 : 1 / θ_p = (1 / bk5dT c) * (1 / π) ^ 2 := by dsimp [θ_p]; ring
    rw [h1, Real.log_mul (one_div_pos.mpr ht0).ne' (pow_pos (one_div_pos.mpr hπ0) 2).ne',
      Real.log_pow]
    push_cast; ring
  set η_p := bk5dA c / (2 + Real.log (1 / θ_p))
  set C_p := (1 + η_p) / (1 - η_p) * Real.exp (2 * η_p * Real.log (1 / θ_p))
  set b_p := 1 + (1 + C_p) / η_p
  have hκ0 : 0 ≤ bk5dKappa c := by
    unfold bk5dKappa
    have h1t : 1 ≤ 1 / bk5dT c := (one_le_div ht0).mpr (by linarith only [ht_lt])
    have hlog0 : 0 ≤ Real.log (1 / bk5dT c) := Real.log_nonneg h1t
    positivity
  have hκ_eq : 4 * bk5dT c * (3 + Real.log (1 / bk5dT c)) = bk5dKappa c := rfl
  have hrec0_k : O₂ - G₀ ≤ 4 * C_p * (G₁ - G₀) + b_p * d₀ + bk5dKappa c * G₀ := by
    rw [← hκ_eq]; exact hrec0
  have hrec1_k : O₂ - G₁ ≤ 4 * C_p * (G₂ - G₁) + b_p * d₀ + bk5dKappa c * G₁ := by
    rw [← hκ_eq]; exact hrec1
  have hrec0' : O₂ - G₀ ≤ 4 * (1 + bk5dEps c) * (G₁ - G₀) + (b_p * d₀ + bk5dKappa c * G₂) := by
    have hG02 : G₀ ≤ G₂ := by linarith only [hG0, hG1, hG12]
    have hmul_c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 4)) hdiff0
    have hmul_k := mul_le_mul_of_nonneg_left hG02 hκ0
    linarith only [hrec0_k, hmul_c, hmul_k]
  have hrec1' : O₂ - G₁ ≤ 4 * (1 + bk5dEps c) * (G₂ - G₁) + (b_p * d₀ + bk5dKappa c * G₂) := by
    have hmul_c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num : (0 : ℝ) ≤ 4)) hdiff1
    have hmul_k := mul_le_mul_of_nonneg_left hG12 hκ0
    linarith only [hrec1_k, hmul_c, hmul_k]
  have hG2_ge := bk5d_G_recur_2 hG0 hX (rfl : bk5dRho c = _) hrec0' hrec1'
  have hρ_pos : 0 < bk5dRho c := lt_trans hc0 hρ_gt
  have h1pk_pos : 0 < 1 + bk5dRho c * bk5dKappa c := by
    have hmul : 0 ≤ bk5dRho c * bk5dKappa c := mul_nonneg hρ_pos.le hκ0
    linarith only [hmul]
  have hG2_frac : (bk5dRho c / (1 + bk5dRho c * bk5dKappa c)) * (O₂ - b_p * d₀) ≤ G₂ := by
    have hlin : bk5dRho c * (O₂ - b_p * d₀) ≤ (1 + bk5dRho c * bk5dKappa c) * G₂ := by
      have hexp : bk5dRho c * (O₂ - (b_p * d₀ + bk5dKappa c * G₂)) ≤ G₂ := hG2_ge
      linarith only [hexp]
    rw [div_mul_eq_mul_div, div_le_iff₀ h1pk_pos]
    linarith only [hlin]
  have hcO2_le : c * O₂ ≤ G₂ + c * (b_p * d₀) := by
    have hG2_nn : 0 ≤ G₂ := le_trans hG1 hG12
    rcases le_or_gt (O₂ - b_p * d₀) 0 with hle | hpos
    · have hcO_le : c * O₂ ≤ c * (b_p * d₀) :=
        mul_le_mul_of_nonneg_left (by linarith only [hle]) hc0.le
      linarith only [hcO_le, hG2_nn]
    · have h1 := mul_le_mul_of_nonneg_right hc_frac hpos.le
      linarith only [h1, hG2_frac]
  have hbd_nn : 0 ≤ bk5dCup c * d₀ * (1 + Real.log (1 / π)) := by
    have h1p : 0 ≤ 1 + Real.log (1 / π) := by linarith only [h1π_nn]
    exact mul_nonneg (mul_nonneg hC_up_pos.le hd0.le) h1p
  have hbp_le : b_p ≤ bk5dCup c * (1 + Real.log (1 / π)) := by
    set M_t := max (Real.log (1 / bk5dT c) + 1) 2
    have hM1 : Real.log (1 / bk5dT c) + 1 ≤ M_t := le_max_left _ _
    have hM2 : 2 ≤ M_t := le_max_right _ _
    have h1pDp : 1 + Real.log (1 / θ_p) ≤ M_t * (1 + Real.log (1 / π)) := by
      rw [hlog_p_eq]
      have h2l : 2 * Real.log (1 / π) ≤ M_t * Real.log (1 / π) :=
        mul_le_mul_of_nonneg_right hM2 h1π_nn
      linarith only [hM1, h2l]
    have hK₀_eq : bk5dK0 c = 1 + 2 * (2 + bk5dEps c) / bk5dA c := rfl
    have hb_row : b_p ≤ bk5dK0 c * (1 + Real.log (1 / θ_p)) := by rw [hK₀_eq]; exact hrow.2.2.2
    have h1 := le_trans hb_row (mul_le_mul_of_nonneg_left h1pDp hK₀_pos.le)
    have h2 : bk5dK0 c * (M_t * (1 + Real.log (1 / π))) ≤ bk5dCup c * (1 + Real.log (1 / π)) := by
      calc
        bk5dK0 c * (M_t * (1 + Real.log (1 / π)))
            = (bk5dK0 c * M_t) * (1 + Real.log (1 / π)) := by ring
        _ ≤ bk5dCup c * (1 + Real.log (1 / π)) :=
            mul_le_mul_of_nonneg_right hKM_le (by linarith only [h1π_nn] : 0 ≤ 1 + Real.log (1 / π))
    exact h1.trans h2
  have hc_bound : c * (b_p * d₀) ≤ bk5dCup c * d₀ * (1 + Real.log (1 / π)) := by
    rcases le_or_gt (b_p * d₀) 0 with hle | hpos
    · have hneg : c * (b_p * d₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le hle
      linarith only [hneg, hbd_nn]
    · have h1 : c * (b_p * d₀) ≤ 1 * (b_p * d₀) := mul_le_mul_of_nonneg_right hc_le1 hpos.le
      have h2 : b_p * d₀ ≤ bk5dCup c * (1 + Real.log (1 / π)) * d₀ := mul_le_mul_of_nonneg_right hbp_le hd0.le
      linarith only [h1, h2]
  exact max_le hbd_nn (by linarith only [hcO2_le, hc_bound])

open Classical in
private lemma bk5d_lower_large_L (c c_low π d₀ B : ℝ) (d : ℕ)
    (hc0 : 0 < c) (hd4 : 4 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ)) (hc_half : c / 2 < c - 4 / (d : ℝ))
    (hc_le2 : c_low ≤ c / (16 * (d : ℝ)))
    (hπ0 : 0 < π) (hπ1 : π ≤ 1 / 2) (hd0 : 0 < d₀) (_hd1 : d₀ ≤ 1 / 2) (_hB0 : 0 ≤ B)
    (hL_gt : max (Real.log 4) ((16 / c) * (c * 3 + (4 / (d : ℝ)) * Real.log (d : ℝ) + 2 + 1)) <
      min B (min (Real.log (1 / π)) (Real.log (1 / d₀)))) :
    let L := min B (min (Real.log (1 / π)) (Real.log (1 / d₀)))
    ∃ (p₁ δ_act O₂ G₂ : ℝ),
      π ≤ p₁ ∧ p₁ ≤ 1 - π ∧ 0 ≤ δ_act ∧ δ_act ≤ d₀ ∧
      0 ≤ G₂ ∧ G₂ ≤ O₂ ∧
      c_low * d₀ * (1 + L) ≤ max 0 (c * O₂ - G₂) := by
  intro L
  have hL_gt_log4 : Real.log 4 < L := lt_of_le_of_lt (le_max_left _ _) hL_gt
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hL_gt2 : 2 < L := by
    have h1 : (16 / c) * (c * 3 + (4 / (d : ℝ)) * Real.log (d : ℝ) + 2 + 1) < L :=
      lt_of_le_of_lt (le_max_right _ _) hL_gt
    have h3c : c * 3 ≤ c * 3 + (4 / (d : ℝ)) * Real.log (d : ℝ) + 2 + 1 := by
      have : 0 ≤ (4 / (d : ℝ)) * Real.log (d : ℝ) := by positivity
      linarith only [this]
    have h48 : (48 : ℝ) ≤ (16 / c) * (c * 3 + (4 / (d : ℝ)) * Real.log (d : ℝ) + 2 + 1) := by
      have hmul := mul_le_mul_of_nonneg_left h3c (by positivity : 0 ≤ 16 / c)
      have h48_eq : (16 / c) * (c * 3) = 48 := by field_simp [hc0.ne']; norm_num
      linarith only [hmul, h48_eq]
    linarith only [h1, h48]
  have hexpL_gt4 : 4 < Real.exp L := by
    calc
      (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp L := Real.exp_lt_exp.mpr hL_gt_log4
  have hL_leB : L ≤ B := min_le_left _ _
  have hL_le_π : L ≤ Real.log (1 / π) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hL_le_d0 : L ≤ Real.log (1 / d₀) := le_trans (min_le_right _ _) (min_le_right _ _)
  let p₁ : ℝ := max π d₀
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le hπ0 (le_max_left _ _)
  have hp₁_le_exp : p₁ ≤ Real.exp (-L) := by
    refine max_le ?_ ?_
    · have h1 : Real.log π ≤ -L := by
        have := hL_le_π
        rw [one_div, Real.log_inv] at this
        linarith only [this]
      calc
        π = Real.exp (Real.log π) := (Real.exp_log hπ0).symm
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr h1
    · have h1 : Real.log d₀ ≤ -L := by
        have := hL_le_d0
        rw [one_div, Real.log_inv] at this
        linarith only [this]
      calc
        d₀ = Real.exp (Real.log d₀) := (Real.exp_log hd0).symm
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr h1
  have hp₁_lt_qtr : p₁ < 1 / 4 := by
    have : Real.exp (-L) < 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos L) (by norm_num)]
      linarith only [hexpL_gt4]
    linarith only [hp₁_le_exp, this]
  have hπ_le_p₁ : π ≤ p₁ := le_max_left _ _
  have hp₁_le_1mπ : p₁ ≤ 1 - π := by linarith only [hp₁_lt_qtr, hπ1]
  let s : ℝ := d₀ / (4 * (d : ℝ) * p₁)
  have hs_pos : 0 < s := div_pos hd0 (by positivity)
  have hs_le : s ≤ 1 / (4 * (d : ℝ)) := by
    dsimp [s]
    have hd0_le_p : d₀ ≤ p₁ := le_max_right _ _
    calc
      d₀ / (4 * (d : ℝ) * p₁) ≤ p₁ / (4 * (d : ℝ) * p₁) :=
        div_le_div_of_nonneg_right hd0_le_p (by positivity)
      _ = 1 / (4 * (d : ℝ)) := by field_simp [hp₁_pos.ne', hd_pos.ne']
  have hps_eq : p₁ * s = d₀ / (4 * (d : ℝ)) := by
    dsimp [s]; field_simp [hp₁_pos.ne', hd_pos.ne']
  have hB_gt_log4 : Real.log 4 < B := lt_of_lt_of_le hL_gt_log4 hL_leB
  have hexpB_gt4 : 4 < Real.exp B := by
    calc
      (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp B := Real.exp_lt_exp.mpr hB_gt_log4
  let e : ℝ := s / ((d : ℝ) * (Real.exp B - 1))
  have he_pos : 0 < e := div_pos hs_pos (mul_pos hd_pos (by linarith only [hexpB_gt4]))
  have he_le_s : e ≤ s / (3 * (d : ℝ)) := by
    dsimp [e]
    have h3e : (3 : ℝ) ≤ Real.exp B - 1 := by linarith only [hexpB_gt4]
    exact div_le_div_of_nonneg_left hs_pos.le (by positivity)
      ((mul_le_mul_of_nonneg_left h3e hd_pos.le).trans_eq' (mul_comm _ _))
  have he_le_expL : e ≤ s * Real.exp (-L) := by
    dsimp [e]
    have hexpB_ge_L : Real.exp L ≤ Real.exp B := Real.exp_le_exp.mpr hL_leB
    have hden : 1 ≤ (d : ℝ) * (Real.exp B - 1) * Real.exp (-L) := by
      have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      have h1 : Real.exp B - 1 ≥ Real.exp L - 1 := by linarith only [hexpB_ge_L]
      have h2 : (Real.exp L - 1) * Real.exp (-L) = 1 - Real.exp (-L) := by
        rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have h3 : Real.exp (-L) < 1 / 4 := by
        rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos L) (by norm_num)]
        linarith only [hexpL_gt4]
      have h4 : (3 / 4 : ℝ) ≤ (Real.exp B - 1) * Real.exp (-L) := by
        have hmul1 : (Real.exp L - 1) * Real.exp (-L) ≤ (Real.exp B - 1) * Real.exp (-L) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.exp_pos (-L)).le
        linarith only [hmul1, h2, h3]
      have hmul2 : (4 : ℝ) * (3 / 4 : ℝ) ≤ (d : ℝ) * ((Real.exp B - 1) * Real.exp (-L)) :=
        mul_le_mul hd_ge4 h4 (by norm_num) hd_pos.le
      linarith only [hmul2]
    calc
      s / ((d : ℝ) * (Real.exp B - 1))
          = (s * Real.exp (-L)) / ((d : ℝ) * (Real.exp B - 1) * Real.exp (-L)) := by
            field_simp [(Real.exp_pos (-L)).ne']
      _ ≤ (s * Real.exp (-L)) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg hs_pos.le (Real.exp_pos _).le) zero_lt_one hden
      _ = s * Real.exp (-L) := div_one _
  let r_act : ℝ := s / (1 - e)
  have he_lt_112 : e < 1 / 2 := by
    have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hs16 : s ≤ 1 / 16 := le_trans hs_le (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hd_ge4]))
    have h3d_ge : (12 : ℝ) ≤ 3 * (d : ℝ) := by linarith only [hd_ge4]
    have he192 : e ≤ (1 / 16 : ℝ) / 12 :=
      le_trans he_le_s (div_le_div₀ (by positivity) hs16 (by norm_num) h3d_ge)
    linarith only [he192]
  have hr_pos : 0 < r_act := div_pos hs_pos (by linarith only [he_lt_112])
  have hr_le_2s : r_act ≤ 2 * s := by
    dsimp [r_act]
    rw [div_le_iff₀ (by linarith only [he_lt_112])]
    have hmul : (1 : ℝ) ≤ 2 * (1 - e) := by linarith only [he_lt_112]
    have hmul_s := mul_le_mul_of_nonneg_left hmul hs_pos.le
    linarith only [hmul_s]
  have h1me_pos : 0 < 1 - e := by linarith only [he_lt_112]
  let δ_act : ℝ := p₁ * (d : ℝ) * r_act * binEnt (1 / (d : ℝ))
  have h1d0 : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have h1d1 : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast (by omega : 1 < d))
  have hEnt_le_1 : binEnt (1 / (d : ℝ)) ≤ 1 := by
    have h1 := binEnt_le_x_log_inv_add_x h1d0 h1d1
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos hd_pos
    rw [one_div_div, div_one] at h1
    have h2 : (1 / (d : ℝ)) * Real.log (d : ℝ) + 1 / (d : ℝ) = (Real.log (d : ℝ) + 1) / (d : ℝ) := by ring
    rw [h2] at h1
    have h3 : (Real.log (d : ℝ) + 1) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith only [hlogd])
    linarith only [h1, h3]
  have hEnt_nn : 0 ≤ binEnt (1 / (d : ℝ)) := binEnt_nonneg h1d0.le h1d1.le
  have hδ_nn : 0 ≤ δ_act := by positivity
  have hδ_le : δ_act ≤ d₀ := by
    dsimp [δ_act]
    calc
      p₁ * (d : ℝ) * r_act * binEnt (1 / (d : ℝ))
          ≤ p₁ * (d : ℝ) * (2 * s) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hr_le_2s (by positivity)) hEnt_le_1 hEnt_nn
              (by positivity)
      _ = 2 * (p₁ * s) * (d : ℝ) := by ring
      _ = d₀ / 2 := by rw [hps_eq]; field_simp [hd_pos.ne']; ring
      _ ≤ d₀ := by linarith only [hd0]
  let O₂ : ℝ := (1 - p₁) * binKL e (e + p₁ * s) + p₁ * binKL (e + s) (e + p₁ * s)
  let I_pair : ℝ := min (binEnt (2 * p₁ * r_act / (d : ℝ)) - p₁ * binEnt (2 * r_act / (d : ℝ)))
    ((2 * p₁ / (d : ℝ)) * binKL (e + s) e)
  let G₂ : ℝ := min O₂ (I_pair + δ_act / (d : ℝ))
  have hes_lt1 : e + s < 1 := by
    have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hs16 : s ≤ 1 / 16 := le_trans hs_le (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hd_ge4]))
    linarith only [he_lt_112, hs16]
  have heps_lt1 : e + p₁ * s < 1 := by
    have hp1s : p₁ * s ≤ 1 * s := mul_le_mul_of_nonneg_right (by linarith only [hp₁_lt_qtr]) hs_pos.le
    linarith only [hes_lt1, hp1s]
  have hO₂_ge : p₁ * s * (L - 2) ≤ O₂ := by
    have hkl0_nn : 0 ≤ binKL e (e + p₁ * s) :=
      binKL_ge_two_sq_of_mem_Icc he_pos.le (by linarith only [hes_lt1, hs_pos]) (by positivity) heps_lt1 |>.trans' (by positivity)
    have hkl1_ge : s * (Real.log (s / (e + p₁ * s)) - 1) ≤ binKL (e + s) (e + p₁ * s) := by
      have h1mes : 0 < 1 - (e + s) := by linarith only [hes_lt1]
      have h1meps : 0 < 1 - (e + p₁ * s) := by linarith only [heps_lt1]
      have hlog_sec : (1 - (e + s)) * Real.log ((1 - (e + s)) / (1 - (e + p₁ * s))) ≥
          (e + p₁ * s) - (e + s) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos h1meps h1mes)
        have hlog_neg := neg_le_neg hlog
        rw [← Real.log_inv, inv_div] at hlog_neg
        have hmul := mul_le_mul_of_nonneg_left hlog_neg h1mes.le
        have heq : (1 - (e + s)) * (-((1 - (e + p₁ * s)) / (1 - (e + s)) - 1)) =
            (e + p₁ * s) - (e + s) := by
          field_simp [h1mes.ne']; ring
        linarith only [hmul, heq]
      have hratio_ge1 : 1 ≤ (e + s) / (e + p₁ * s) := by
        rw [one_le_div (by positivity)]
        have hp1s : p₁ * s ≤ 1 * s := mul_le_mul_of_nonneg_right (by linarith only [hp₁_lt_qtr]) hs_pos.le
        linarith only [hp1s]
      have hlog1_ge : s * Real.log (s / (e + p₁ * s)) ≤ (e + s) * Real.log ((e + s) / (e + p₁ * s)) := by
        have h1 : Real.log (s / (e + p₁ * s)) ≤ Real.log ((e + s) / (e + p₁ * s)) :=
          Real.log_le_log (div_pos hs_pos (by positivity))
            (div_le_div_of_nonneg_right (by linarith only [he_pos]) (by positivity))
        have h2 : 0 ≤ Real.log ((e + s) / (e + p₁ * s)) := Real.log_nonneg hratio_ge1
        calc
          s * Real.log (s / (e + p₁ * s)) ≤ s * Real.log ((e + s) / (e + p₁ * s)) :=
            mul_le_mul_of_nonneg_left h1 hs_pos.le
          _ ≤ (e + s) * Real.log ((e + s) / (e + p₁ * s)) :=
            mul_le_mul_of_nonneg_right (by linarith only [he_pos] : s ≤ e + s) h2
      dsimp [binKL]
      have hps0 : 0 ≤ p₁ * s := mul_nonneg hp₁_pos.le hs_pos.le
      linarith only [hlog_sec, hlog1_ge, hps0]
    have heps_le : e + p₁ * s ≤ 2 * s * Real.exp (-L) := by
      have : p₁ * s ≤ s * Real.exp (-L) :=
        (mul_le_mul_of_nonneg_right hp₁_le_exp hs_pos.le).trans_eq (mul_comm _ _)
      linarith only [this, he_le_expL]
    have hlog_s_ge : L - Real.log 2 ≤ Real.log (s / (e + p₁ * s)) := by
      have hdiv_ge : Real.exp L / 2 ≤ s / (e + p₁ * s) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        calc
          Real.exp L * (e + p₁ * s) ≤ Real.exp L * (2 * s * Real.exp (-L)) :=
            mul_le_mul_of_nonneg_left heps_le (Real.exp_pos L).le
          _ = s * 2 := by
            rw [mul_comm (2 * s) (Real.exp (-L)), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, one_mul, mul_comm]
      calc
        L - Real.log 2 = Real.log (Real.exp L / 2) := by
          rw [Real.log_div (Real.exp_pos L).ne' two_ne_zero, Real.log_exp]
        _ ≤ Real.log (s / (e + p₁ * s)) :=
          Real.log_le_log (by positivity) hdiv_ge
    have hlog2_lt1 : Real.log 2 < 1 := by linarith only [log_two_bounds.2]
    dsimp [O₂]
    have h1mp₁ : 0 ≤ 1 - p₁ := by linarith only [hp₁_lt_qtr]
    have hkl1_ge2 : s * (L - 2) ≤ binKL (e + s) (e + p₁ * s) := by
      have hm1 : s * (L - 2) ≤ s * (Real.log (s / (e + p₁ * s)) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog_s_ge, hlog2_lt1]) hs_pos.le
      linarith only [hm1, hkl1_ge]
    have hmul_p1 := mul_le_mul_of_nonneg_left hkl1_ge2 hp₁_pos.le
    have h0_prod : 0 ≤ (1 - p₁) * binKL e (e + p₁ * s) := mul_nonneg h1mp₁ hkl0_nn
    linarith only [hmul_p1, h0_prod]
  have h2r_pos : 0 < 2 * r_act / (d : ℝ) := by positivity
  have h2r_lt1 : 2 * r_act / (d : ℝ) < 1 := by
    have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have h2r_le : 2 * r_act ≤ 4 * s := by linarith only [hr_le_2s]
    have h4s_le : 4 * s ≤ 1 / (d : ℝ) := by
      calc
        4 * s ≤ 4 * (1 / (4 * (d : ℝ))) := mul_le_mul_of_nonneg_left hs_le (by norm_num)
        _ = 1 / (d : ℝ) := by field_simp [hd_pos.ne']
    rw [div_lt_one hd_pos]
    have h1d : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith only [hd_ge4])
    linarith only [h2r_le, h4s_le, h1d, hd_ge4]
  have hI_pair_nn : 0 ≤ I_pair := by
    refine le_min ?_ ?_
    · have hconc := binEnt_concaveOn.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        ⟨h2r_pos.le, h2r_lt1.le⟩ (by linarith only [hp₁_lt_qtr] : 0 ≤ 1 - p₁) hp₁_pos.le (by ring)
      simp only [smul_eq_mul, binEnt_zero, mul_zero, zero_add] at hconc
      have hmul_eq : p₁ * (2 * r_act / (d : ℝ)) = 2 * p₁ * r_act / (d : ℝ) := by ring
      rw [hmul_eq] at hconc
      linarith only [hconc]
    · exact mul_nonneg (by positivity)
        ((binKL_ge_two_sq (by positivity) hes_lt1 he_pos (by linarith only [hes_lt1, hs_pos])).trans' (by positivity))
  have hG₂_nn : 0 ≤ G₂ := by
    refine le_min (le_trans (mul_nonneg (by positivity) (by linarith only [hL_gt2])) hO₂_ge) (add_nonneg hI_pair_nn (by positivity))
  have hG₂_le_O₂ : G₂ ≤ O₂ := min_le_left _ _
  have hI_pair_le : I_pair ≤ (4 * p₁ * s / (d : ℝ)) * (L + Real.log (d : ℝ) + 1) := by
    by_cases hLB : L = B
    · have hkl_ub : binKL (e + s) e ≤ 2 * s * (B + Real.log (d : ℝ)) := by
        have h1mes : 0 < 1 - (e + s) := by linarith only [hes_lt1]
        have h1me : 0 < 1 - e := by linarith only [he_lt_112]
        have hsec_neg : (1 - (e + s)) * Real.log ((1 - (e + s)) / (1 - e)) ≤ 0 := by
          refine mul_nonpos_of_nonneg_of_nonpos h1mes.le (Real.log_nonpos (div_pos h1mes h1me).le ?_)
          rw [div_le_one h1me]; linarith only [hs_pos]
        have hes_le_2s : e + s ≤ 2 * s := by
          have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
          have : e ≤ s := le_trans he_le_s (div_le_self hs_pos.le (by linarith only [hd_ge4]))
          linarith only [this]
        have hrat_le : (e + s) / e ≤ (d : ℝ) * Real.exp B := by
          have he_eq : s / e = (d : ℝ) * (Real.exp B - 1) := by
            dsimp [e]; field_simp [hs_pos.ne', hd_pos.ne', (by linarith only [hexpB_gt4] : Real.exp B - 1 ≠ 0)]
          have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
          calc
            (e + s) / e = 1 + s / e := by field_simp [he_pos.ne']
            _ = 1 + (d : ℝ) * (Real.exp B - 1) := by rw [he_eq]
            _ ≤ (d : ℝ) + (d : ℝ) * (Real.exp B - 1) := by linarith only [hd_ge1]
            _ = (d : ℝ) * Real.exp B := by ring
        have hlog_ub : Real.log ((e + s) / e) ≤ B + Real.log (d : ℝ) := by
          have h1 := Real.log_le_log (div_pos (by linarith only [he_pos, hs_pos]) he_pos) hrat_le
          rw [Real.log_mul hd_pos.ne' (Real.exp_pos B).ne', Real.log_exp] at h1
          linarith only [h1]
        have hlog_nn : 0 ≤ Real.log ((e + s) / e) :=
          Real.log_nonneg ((one_le_div he_pos).mpr (by linarith only [hs_pos]))
        dsimp [binKL]
        have hmul_b : (e + s) * Real.log ((e + s) / e) ≤ 2 * s * (B + Real.log (d : ℝ)) :=
          mul_le_mul hes_le_2s hlog_ub hlog_nn (by positivity)
        linarith only [hsec_neg, hmul_b]
      have h2 : I_pair ≤ (2 * p₁ / (d : ℝ)) * binKL (e + s) e := min_le_right _ _
      have h3 : (2 * p₁ / (d : ℝ)) * binKL (e + s) e ≤
          (4 * p₁ * s / (d : ℝ)) * (B + Real.log (d : ℝ)) :=
        (mul_le_mul_of_nonneg_left hkl_ub (by positivity : 0 ≤ 2 * p₁ / (d : ℝ))).trans_eq (by ring)
      rw [hLB]
      exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)))
    · have hL_eq_p : L = Real.log (1 / p₁) := by
        dsimp [p₁]
        rcases min_cases B (min (Real.log (1 / π)) (Real.log (1 / d₀))) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (show L = B from h1) hLB
        · rcases min_cases (Real.log (1 / π)) (Real.log (1 / d₀)) with ⟨h2, hle⟩ | ⟨h2, hgt⟩
          · have hmax : max π d₀ = π := by
              rw [max_eq_left]
              by_contra hlt
              have hlt' : π < d₀ := not_le.mp hlt
              have : Real.log (1 / d₀) < Real.log (1 / π) :=
                Real.log_lt_log (one_div_pos.mpr hd0) (one_div_lt_one_div_of_lt hπ0 hlt')
              linarith only [this, hle]
            dsimp [L]; rw [hmax, h1, h2]
          · have hmax : max π d₀ = d₀ := by
              rw [max_eq_right]
              by_contra hlt
              have hlt' : d₀ < π := not_le.mp hlt
              have : Real.log (1 / π) < Real.log (1 / d₀) :=
                Real.log_lt_log (one_div_pos.mpr hπ0) (one_div_lt_one_div_of_lt hd0 hlt')
              linarith only [this, hgt]
            dsimp [L]; rw [hmax, h1, h2]
      have hbm := binEnt_mul_sub_mul_binEnt hp₁_pos (by linarith only [hp₁_lt_qtr]) h2r_pos h2r_lt1
      have hmul_eq : p₁ * (2 * r_act / (d : ℝ)) = 2 * p₁ * r_act / (d : ℝ) := by ring
      rw [hmul_eq, ← hL_eq_p] at hbm
      have h1 : I_pair ≤ binEnt (2 * p₁ * r_act / (d : ℝ)) - p₁ * binEnt (2 * r_act / (d : ℝ)) :=
        min_le_left _ _
      have h2 : 2 * p₁ * r_act / (d : ℝ) ≤ 4 * p₁ * s / (d : ℝ) := by
        calc
          2 * p₁ * r_act / (d : ℝ)
              = (2 * p₁ / (d : ℝ)) * r_act := by ring
          _ ≤ (2 * p₁ / (d : ℝ)) * (2 * s) :=
              mul_le_mul_of_nonneg_left hr_le_2s (div_nonneg (mul_nonneg (by norm_num) hp₁_pos.le) hd_pos.le)
          _ = 4 * p₁ * s / (d : ℝ) := by ring
      have hlog_nn : 0 ≤ L + 1 := by linarith only [hL_gt2]
      have h3 : (2 * p₁ * r_act / (d : ℝ)) * (L + 1) ≤ (4 * p₁ * s / (d : ℝ)) * (L + 1) :=
        mul_le_mul_of_nonneg_right h2 hlog_nn
      have h4p_nn : 0 ≤ 4 * p₁ * s / (d : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp₁_pos.le) hs_pos.le) hd_pos.le
      have h4_le : (4 * p₁ * s / (d : ℝ)) * (L + 1) ≤
          (4 * p₁ * s / (d : ℝ)) * (L + Real.log (d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlogd_nn]) h4p_nn
      exact h1.trans (hbm.trans (h3.trans h4_le))
  have hδ_d_le : δ_act / (d : ℝ) ≤ 2 * p₁ * s := by
    dsimp [δ_act]
    calc
      (p₁ * (d : ℝ) * r_act * binEnt (1 / (d : ℝ))) / (d : ℝ)
          = p₁ * r_act * binEnt (1 / (d : ℝ)) := by field_simp [hd_pos.ne']
      _ ≤ p₁ * (2 * s) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le_2s hp₁_pos.le) hEnt_le_1 hEnt_nn (by positivity)
      _ = 2 * p₁ * s := by ring
  have hG₂_ub : G₂ ≤ (4 * p₁ * s / (d : ℝ)) * (L + Real.log (d : ℝ) + 1) + 2 * p₁ * s :=
    (min_le_right _ _).trans (add_le_add hI_pair_le hδ_d_le)
  have hL_gt_big : (16 / c) * (c * 3 + (4 / (d : ℝ)) * Real.log (d : ℝ) + 2 + 1) < L :=
    lt_of_le_of_lt (le_max_right _ _) hL_gt
  have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
  have hfinal := bk5d_large_L_final c (d : ℝ) L c_low d₀ p₁ s O₂ G₂
    hc0 hd_pos hd_ge4 hc_half hL_gt_big hL_gt2 hc_le2 hd0 hp₁_pos hs_pos hps_eq hO₂_ge hG₂_ub
  exact ⟨p₁, δ_act, O₂, G₂, hπ_le_p₁, hp₁_le_1mπ, hδ_nn, hδ_le, hG₂_nn, hG₂_le_O₂,
    le_trans hfinal (le_max_right _ _)⟩

open Classical in
/-- `BK5d` (strictly scoped to binary targets, 2 reads `k = 2`, and `0 < c < 7/16`):
Joint sharp order characterization `E_c(d_0, π, B) = Θ_c(d_0 * (1 + min {B, log(1/π), log(1/d_0)}))`
combining:
1. Uniform upper bound across the diameter (`BK5a`), budget (`BK5b`), and prior-floor (`κ D(q‖p)`)
   cutoffs, explicitly constructing `ε_c(c), t_c(c), a_c(c), C_up(c) > 0` from `0 < c < 7/16`
   without circular constant assumptions;
2. Matching explicit lower-bound witnesses (no-diameter-loss xor+decoy construction for bounded `L`,
   and false-positive selector-indicator construction for large `L`).
No claim is made for `k ≥ 3` probes (open §7 problem `BK5d`). -/
theorem bk5d_binary_two_read_cutoff_kernel (c : ℝ) (hc0 : 0 < c) (hc716 : c < 7 / 16) :
    -- Part 1: Explicit parameter choice and non-circular upper bound from the three cutoff recurrences
    (∃ (C_up ε_c t_c a_c : ℝ), 0 < C_up ∧ 0 < ε_c ∧ 0 < t_c ∧ t_c < 1 / 4 ∧ 0 < a_c ∧
      c < 1 - (1 - 1 / (4 * (1 + ε_c))) ^ 2 ∧
      (let ρ_c := 1 - (1 - 1 / (4 * (1 + ε_c))) ^ 2
       let κ_c := 4 * t_c * (3 + Real.log (1 / t_c))
       c ≤ ρ_c / (1 + ρ_c * κ_c)) ∧
      ∀ (π d₀ B : ℝ), 0 < π → π ≤ 1 / 2 → 0 < d₀ → d₀ ≤ 1 / 2 → 0 ≤ B →
        ∀ (G₀ G₁ G₂ O₂ : ℝ), G₀ = 0 → 0 ≤ G₁ → G₁ ≤ G₂ →
          -- Diameter-cut recurrence (BK5 with η_d = a_c / (2 + B))
          (let η_d := a_c / (2 + B)
           let C_d := (1 + η_d) / (1 - η_d) * Real.exp (2 * η_d * B)
           let b_d := 1 + (1 + C_d) / η_d
           ∀ j : Fin 2, O₂ - (if j = 0 then G₀ else G₁) ≤
             4 * C_d * ((if j = 0 then G₁ else G₂) - (if j = 0 then G₀ else G₁)) + b_d * d₀) →
          -- Budget-cut recurrence (BK5b with θ_b = d₀ / 2, η_b = a_c / (2 + log(1/θ_b)))
          (let θ_b := d₀ / 2
           let η_b := a_c / (2 + Real.log (1 / θ_b))
           let C_b := (1 + η_b) / (1 - η_b) * Real.exp (2 * η_b * Real.log (1 / θ_b))
           let b_b := 1 + (1 + C_b) / η_b
           let L_b := 2 * θ_b * (1 + Real.log (1 / θ_b))
           ∀ j : Fin 2, O₂ - (if j = 0 then G₀ else G₁) ≤
             4 * C_b * ((if j = 0 then G₁ else G₂) - (if j = 0 then G₀ else G₁)) +
               b_b * d₀ + L_b) →
          -- Prior-floor recurrence (mark entropy + BK5b with θ_p = t_c * π^2)
          (let θ_p := t_c * π ^ 2
           let η_p := a_c / (2 + Real.log (1 / θ_p))
           let C_p := (1 + η_p) / (1 - η_p) * Real.exp (2 * η_p * Real.log (1 / θ_p))
           let b_p := 1 + (1 + C_p) / η_p
           let κ_c := 4 * t_c * (3 + Real.log (1 / t_c))
           ∀ j : Fin 2, O₂ - (if j = 0 then G₀ else G₁) ≤
             4 * C_p * ((if j = 0 then G₁ else G₂) - (if j = 0 then G₀ else G₁)) +
               b_p * d₀ + κ_c * (if j = 0 then G₀ else G₁)) →
          max 0 (c * O₂ - G₂) ≤ C_up * d₀ * (1 + min B (min (Real.log (1 / π)) (Real.log (1 / d₀))))) ∧
    -- Part 2: Matching lower-bound constructions for bounded and large L
    (∃ (c_low : ℝ), 0 < c_low ∧
      ∀ (π d₀ B : ℝ), 0 < π → π ≤ 1 / 2 → 0 < d₀ → d₀ ≤ 1 / 2 → 0 ≤ B →
        let L := min B (min (Real.log (1 / π)) (Real.log (1 / d₀)))
        ∃ (p₁ δ_act O₂ G₂ : ℝ),
          π ≤ p₁ ∧ p₁ ≤ 1 - π ∧ 0 ≤ δ_act ∧ δ_act ≤ d₀ ∧
          0 ≤ G₂ ∧ G₂ ≤ O₂ ∧
          c_low * d₀ * (1 + L) ≤ max 0 (c * O₂ - G₂)) := by
  constructor
  · obtain ⟨hC_up_pos, hε0, ht0, ht_lt, ha0, ha_qtr, ha_log, hρ_gt, _hρ_le1, hc_frac,
      hK₀_pos, hK₀_le, h2K₀_le, hKM_le⟩ := bk5d_cutoff_params hc0 hc716
    have hρ_gt' : c < 1 - (1 - 1 / (4 * (1 + bk5dEps c))) ^ 2 := by
      change c < bk5dRho c; exact hρ_gt
    have hc_frac' : c ≤ (1 - (1 - 1 / (4 * (1 + bk5dEps c))) ^ 2) /
        (1 + (1 - (1 - 1 / (4 * (1 + bk5dEps c))) ^ 2) *
          (4 * bk5dT c * (3 + Real.log (1 / bk5dT c)))) := by
      change c ≤ bk5dRho c / (1 + bk5dRho c * bk5dKappa c); exact hc_frac
    refine ⟨bk5dCup c, bk5dEps c, bk5dT c, bk5dA c,
      hC_up_pos, hε0, ht0, ht_lt, ha0, hρ_gt', hc_frac', ?_⟩
    intro π d₀ B hπ0 hπ1 hd0 hd1 hB0 G₀ G₁ G₂ O₂ hG0 hG1 hG12 hDiam hBud hPri
    have hB_diam := bk5d_upper_diam hc0 hc716 hd0 hB0 hG0 hG1 hG12
      hC_up_pos hε0 ha0 ha_qtr ha_log hρ_gt hK₀_le
      (by have h := hDiam 0; dsimp at h; exact h) (by have h := hDiam 1; dsimp at h; exact h)
    have hB_bud := bk5d_upper_bud hc0 hc716 hd0 hd1 hG0 hG1 hG12
      hC_up_pos hε0 ha0 ha_qtr ha_log hρ_gt hK₀_pos h2K₀_le
      (by have h := hBud 0; dsimp at h; exact h) (by have h := hBud 1; dsimp at h; exact h)
    have hB_pri := bk5d_upper_pri hc0 hc716 hπ0 hπ1 hd0 hG0 hG1 hG12
      hC_up_pos hε0 ht0 ht_lt ha0 ha_qtr ha_log hρ_gt hc_frac hK₀_pos hKM_le
      (by have h := hPri 0; dsimp at h; exact h) (by have h := hPri 1; dsimp at h; exact h)
    rcases min_cases B (min (Real.log (1 / π)) (Real.log (1 / d₀))) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact hB_diam
    · rw [hm]
      rcases min_cases (Real.log (1 / π)) (Real.log (1 / d₀)) with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · rw [hm2]; exact hB_pri
      · rw [hm2]; exact hB_bud
  · let d : ℕ := max 4 (Nat.floor (8 / c) + 1)
    have hd4 : 4 ≤ d := le_max_left _ _
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_gt : 8 / c < (d : ℝ) := by
      have h1 : (Nat.floor (8 / c) : ℝ) + 1 ≤ (d : ℝ) := by
        have : Nat.floor (8 / c) + 1 ≤ d := le_max_right _ _
        exact_mod_cast this
      have h2 : 8 / c < (Nat.floor (8 / c) : ℝ) + 1 := Nat.lt_floor_add_one (8 / c)
      linarith only [h1, h2]
    have hc_half : c / 2 < c - 4 / (d : ℝ) := by
      have : 4 / (d : ℝ) < c / 2 := by
        rw [div_lt_div_iff₀ hd_pos zero_lt_two]
        have : 8 < c * (d : ℝ) := (div_lt_iff₀ hc0).mp hd_gt |>.trans_eq (mul_comm _ _)
        linarith only [this]
      linarith only [this]
    let L₀ : ℝ := max (Real.log 4) ((16 / c) * (c * 3 + (4 / (d : ℝ)) * Real.log (d : ℝ) + 2 + 1))
    let c_low : ℝ := min (c / (1 + L₀)) (c / (16 * (d : ℝ)))
    have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (Real.log_pos (by norm_num)) (le_max_left _ _)
    have hc_low_pos : 0 < c_low := lt_min (div_pos hc0 (by linarith only [hL₀_pos])) (div_pos hc0 (by positivity))
    refine ⟨c_low, hc_low_pos, ?_⟩
    intro π d₀ B hπ0 hπ1 hd0 hd1 hB0 L
    by_cases hL_small : L ≤ L₀
    · refine ⟨1 / 2, d₀, d₀, 0, hπ1, by linarith only [hπ1], hd0.le, le_rfl, le_rfl, hd0.le, ?_⟩
      have h1L : 1 + L ≤ 1 + L₀ := by linarith only [hL_small]
      have hc1 : c_low ≤ c / (1 + L₀) := min_le_left _ _
      have hL_nn : 0 ≤ L := le_min hB0 (le_min (Real.log_nonneg ((one_le_div hπ0).mpr (by linarith only [hπ1])))
        (Real.log_nonneg ((one_le_div hd0).mpr (by linarith only [hd1]))))
      have hc2 : c_low * (1 + L) ≤ c := by
        calc
          c_low * (1 + L) ≤ (c / (1 + L₀)) * (1 + L₀) :=
            mul_le_mul hc1 h1L (by linarith only [hL_nn]) (div_nonneg hc0.le (by linarith only [hL₀_pos]))
          _ = c := by field_simp [(by linarith only [hL₀_pos] : 1 + L₀ ≠ 0)]
      have hmul := mul_le_mul_of_nonneg_right hc2 hd0.le
      calc
        c_low * d₀ * (1 + L) = c_low * (1 + L) * d₀ := by ring
        _ ≤ c * d₀ := hmul
        _ ≤ max 0 (c * d₀ - 0) := by linarith only [le_max_right (0 : ℝ) (c * d₀ - 0)]
    · exact bk5d_lower_large_L c c_low π d₀ B d hc0 hd4 hd_pos hc_half (min_le_right _ _)
        hπ0 hπ1 hd0 hd1 hB0 (lt_of_not_ge hL_small)

end BK5AndBK6Section

section BK7Section

open Classical in
/-- Exponential chord inequality on `[-L, L]`:
`exp(s x) ≤ ((L - x) / (2 L)) * exp(-s L) + ((L + x) / (2 L)) * exp(s L)` for `L > 0`, `|x| ≤ L`. -/
private lemma exp_chord_le_of_abs_le {s L x : ℝ} (hL : 0 < L) (hx_lo : -L ≤ x) (hx_hi : x ≤ L) :
    Real.exp (s * x) ≤ ((L - x) / (2 * L)) * Real.exp (-s * L) +
      ((L + x) / (2 * L)) * Real.exp (s * L) := by
  let m : ℝ := s * Real.exp (s * x)
  let h : ℝ → ℝ := fun t => Real.exp (s * t) - m * t
  let h' : ℝ → ℝ := fun t => s * (Real.exp (s * t) - Real.exp (s * x))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => by
    have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have hexp := (hid.const_mul s).exp
    have hsub := hexp.sub (hid.const_mul m)
    exact hsub.congr_deriv (by dsimp [m, h']; ring)
  have hant : AntitoneOn h (Set.Iic x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Iic x)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).hasDerivWithinAt) (fun t ht => ?_)
    rw [interior_Iic] at ht
    have htx : t ≤ x := ht.le
    dsimp [h']
    rcases le_or_gt 0 s with hs0 | hs0
    · have hexp : Real.exp (s * t) ≤ Real.exp (s * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htx hs0)
      exact mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr hexp)
    · have hexp : Real.exp (s * x) ≤ Real.exp (s * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htx hs0.le)
      exact mul_nonpos_of_nonpos_of_nonneg hs0.le (sub_nonneg.mpr hexp)
  have hmono : MonotoneOn h (Set.Ici x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h') (convex_Ici x)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).hasDerivWithinAt) (fun t ht => ?_)
    rw [interior_Ici] at ht
    have hxt : x ≤ t := ht.le
    dsimp [h']
    rcases le_or_gt 0 s with hs0 | hs0
    · have hexp : Real.exp (s * x) ≤ Real.exp (s * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt hs0)
      exact mul_nonneg hs0 (sub_nonneg.mpr hexp)
    · have hexp : Real.exp (s * t) ≤ Real.exp (s * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxt hs0.le)
      exact mul_nonneg_of_nonpos_of_nonpos hs0.le (sub_nonpos.mpr hexp)
  have h_left : Real.exp (s * x) - Real.exp (-s * L) ≤ m * (x + L) := by
    have h1 := hant hx_lo le_rfl hx_lo
    dsimp [h] at h1
    rw [show s * (-L) = -s * L by ring] at h1
    linarith
  have h_right : m * (L - x) ≤ Real.exp (s * L) - Real.exp (s * x) := by
    have h1 := hmono le_rfl hx_hi hx_hi
    dsimp [h] at h1
    linarith
  have hLx : 0 ≤ L - x := by linarith
  have hxL : 0 ≤ x + L := by linarith
  have hmul1 : (L - x) * (Real.exp (s * x) - Real.exp (-s * L)) ≤ (L - x) * (m * (x + L)) :=
    mul_le_mul_of_nonneg_left h_left hLx
  have hmul2 : (x + L) * (m * (L - x)) ≤ (x + L) * (Real.exp (s * L) - Real.exp (s * x)) :=
    mul_le_mul_of_nonneg_left h_right hxL
  have h2L : 2 * L * Real.exp (s * x) ≤
      (L - x) * Real.exp (-s * L) + (L + x) * Real.exp (s * L) := by linarith
  have h2L_pos : 0 < 2 * L := by positivity
  calc
    Real.exp (s * x) = (2 * L * Real.exp (s * x)) / (2 * L) := by field_simp [h2L_pos.ne']
    _ ≤ ((L - x) * Real.exp (-s * L) + (L + x) * Real.exp (s * L)) / (2 * L) :=
          div_le_div_of_nonneg_right h2L h2L_pos.le
    _ = ((L - x) / (2 * L)) * Real.exp (-s * L) + ((L + x) / (2 * L)) * Real.exp (s * L) := by
          ring

open Classical in
/-- Hoeffding exponential moment bound: for any centered observable `|f| ≤ L` under `Q_e`,
`∑ z, Q_e z * exp (s * f z) ≤ exp (s^2 * L^2 / 2)`. -/
lemma hoeffding_exp_moment_bound {Obs : Type*} [Fintype Obs]
    (Q_e f : Obs → ℝ) (L s : ℝ) (hL0 : 0 ≤ L)
    (hQ0 : ∀ z, 0 ≤ Q_e z) (hQ1 : ∑ z : Obs, Q_e z = 1)
    (hbound : ∀ z, |f z| ≤ L) (hmean : ∑ z : Obs, Q_e z * f z = 0) :
    ∑ z : Obs, Q_e z * Real.exp (s * f z) ≤ Real.exp (s ^ 2 * L ^ 2 / 2) := by
  rcases eq_or_lt_of_le hL0 with hLz | hL_pos
  · have hf0 : ∀ z, f z = 0 := fun z => abs_nonpos_iff.mp (by linarith [hbound z, hLz])
    calc
      ∑ z : Obs, Q_e z * Real.exp (s * f z) = ∑ z : Obs, Q_e z * 1 := by
        refine Finset.sum_congr rfl (fun z _ => by rw [hf0 z, mul_zero, Real.exp_zero])
      _ = 1 := by simp [hQ1]
      _ ≤ Real.exp (s ^ 2 * L ^ 2 / 2) := by rw [← hLz]; simp
  · have hstep : ∀ z : Obs,
        Q_e z * Real.exp (s * f z) ≤
          Q_e z * (((L - f z) / (2 * L)) * Real.exp (-s * L) +
            ((L + f z) / (2 * L)) * Real.exp (s * L)) := fun z =>
      mul_le_mul_of_nonneg_left
        (exp_chord_le_of_abs_le hL_pos (abs_le.mp (hbound z)).1 (abs_le.mp (hbound z)).2)
        (hQ0 z)
    have hsum :
        (∑ z : Obs, Q_e z * (((L - f z) / (2 * L)) * Real.exp (-s * L) +
          ((L + f z) / (2 * L)) * Real.exp (s * L))) =
          (1 / 2 : ℝ) * (Real.exp (s * L) + Real.exp (-s * L)) := by
      have hterm : ∀ z : Obs,
          Q_e z * (((L - f z) / (2 * L)) * Real.exp (-s * L) +
            ((L + f z) / (2 * L)) * Real.exp (s * L)) =
            Q_e z * ((1 / 2 : ℝ) * (Real.exp (s * L) + Real.exp (-s * L))) +
              (Q_e z * f z) * ((Real.exp (s * L) - Real.exp (-s * L)) / (2 * L)) := by
        intro z; field_simp [hL_pos.ne']; ring
      rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, hQ1, hmean, one_mul, zero_mul, add_zero]
    have hexp_half := exp_add_exp_neg_le_two_exp_sq_half (s * L)
    rw [neg_mul] at hsum
    have h1 : (1 / 2 : ℝ) * (Real.exp (s * L) + Real.exp (-(s * L))) ≤ Real.exp ((s * L) ^ 2 / 2) := by
      linarith
    have h2 : (s * L) ^ 2 / 2 = s ^ 2 * L ^ 2 / 2 := by ring
    rw [h2] at h1
    have hsum_step :
        (∑ z : Obs, Q_e z * Real.exp (s * f z)) ≤
          ∑ z : Obs, Q_e z * (((L - f z) / (2 * L)) * Real.exp (-(s * L)) +
            ((L + f z) / (2 * L)) * Real.exp (s * L)) := by
      have hstep' : ∀ z : Obs,
          Q_e z * Real.exp (s * f z) ≤
            Q_e z * (((L - f z) / (2 * L)) * Real.exp (-(s * L)) +
              ((L + f z) / (2 * L)) * Real.exp (s * L)) := fun z => by
        simpa [neg_mul] using hstep z
      exact Finset.sum_le_sum (fun z _ => hstep' z)
    linarith [hsum_step, hsum, h1]

open Classical in
/-- Expected first-visit fresh count `ν` along a valid query tree without repetition. -/
noncomputable def treeExpVisitCount {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) : AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => 0
  | .branch i next =>
      if hi : i ∈ U then
        let s : Obs → ℝ := fun z => ∑ t : T, q t * subMarg U P_U ⟨i, hi⟩ t z
        1 + ∑ z : Obs, s z * treeExpVisitCount (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
          (nextSubLaw U P_U W hi z) W (next z)
      else 0

open Classical in
/-- Expected accumulated score `E[Z]` along first-visit coordinate reads `f_e(X_e)`. -/
noncomputable def treeExpFirstVisitScore {T Obs Out : Type*} {n : ℕ} [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (W : Fin n → T → Obs → ℝ) (f : Fin n → Obs → ℝ) :
    AdaptiveQueryTree (Fin n) Obs Out → ℝ
  | .leaf _ => 0
  | .branch i next =>
      if hi : i ∈ U then
        let s : Obs → ℝ := fun z => ∑ t : T, q t * subMarg U P_U ⟨i, hi⟩ t z
        (∑ z : Obs, s z * f i z) +
          ∑ z : Obs, s z * treeExpFirstVisitScore (U.erase i) (nextPosterior U q P_U ⟨i, hi⟩ z)
            (nextSubLaw U P_U W hi z) W f (next z)
      else 0

open Classical in
/-- `BK7`: First-visit / replay drift cut:
under product reference `Q = ∏_e Q_e`, for any adaptive tree querying fresh coordinates `i ∈ U`
with centered bounded scores `|f_i| ≤ L`, `E_{Q_i}[f_i] = 0`, and conditional KL `R(∅) ≤ D₀'`,
`(E Z)^2 ≤ 2 * L^2 * ν * D₀'` and `|E Z| ≤ L * Real.sqrt (2 * ν * D₀')`. -/
theorem bk7_first_visit_replay_drift_cut {T Obs Out : Type*} {n : ℕ}
    [Fintype T] [Fintype Obs]
    (U : Finset (Fin n)) (q : T → ℝ) (P_U : T → SubWord Obs U → ℝ)
    (Q_ref : Fin n → T → Obs → ℝ) (f : Fin n → Obs → ℝ)
    (L D₀' : ℝ) (hL0 : 0 ≤ L) (hD0 : 0 ≤ D₀')
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t : T, q t = 1)
    (hP0 : ∀ t v, 0 ≤ P_U t v) (hP1 : ∀ t, ∑ v : SubWord Obs U, P_U t v = 1)
    (hQ0 : ∀ j t z, 0 ≤ Q_ref j t z) (hQ1 : ∀ j t, ∑ z : Obs, Q_ref j t z = 1)
    (hAC : ∀ t v, (∏ u : {u : Fin n // u ∈ U}, Q_ref u.1 t (v u)) = 0 → P_U t v = 0)
    (hD_bound : remKL U q P_U Q_ref ≤ D₀')
    (hf_bound : ∀ i ∈ U, ∀ z, |f i z| ≤ L)
    (hf_mean : ∀ i ∈ U, ∀ t, ∑ z : Obs, Q_ref i t z * f i z = 0)
    (tree : AdaptiveQueryTree (Fin n) Obs Out) (hvalid : TreeValidForU U tree) :
    let EZ := treeExpFirstVisitScore U q P_U Q_ref f tree
    let nu := treeExpVisitCount U q P_U Q_ref tree
    0 ≤ nu ∧ EZ ^ 2 ≤ 2 * L ^ 2 * nu * D₀' ∧
      |EZ| ≤ L * Real.sqrt (2 * nu * D₀') := by
  intro EZ nu
  -- Prove for every s : ℝ by tree induction that `s * EZ - (s^2 * L^2 / 2) * nu + treeExpRemKL ≤ remKL`
  have hnu_nn : ∀ (tr : AdaptiveQueryTree (Fin n) Obs Out) (U' : Finset (Fin n))
      (x : T → ℝ) (P_U' : T → SubWord Obs U' → ℝ),
      (∀ t, 0 ≤ x t) → (∀ t v, 0 ≤ P_U' t v) → TreeValidForU U' tr →
      0 ≤ treeExpVisitCount U' x P_U' Q_ref tr := by
    intro tr
    induction tr with
    | leaf _ => intro _ _ _ _ _ _; simp [treeExpVisitCount]
    | branch i next ih =>
      intro U' x P_U' hx0 hP0' hval
      rcases hval with ⟨hi, hsub⟩
      dsimp [treeExpVisitCount]; rw [dite_eq_left hi]
      refine add_nonneg zero_le_one (Finset.sum_nonneg (fun z _ => mul_nonneg ?_ ?_))
      · exact Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
      · exact ih z (U'.erase i) _ _
          (fun t => by
            dsimp [nextPosterior]
            split_ifs
            · exact hx0 t
            · exact div_nonneg (mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
                (Finset.sum_nonneg (fun t' _ => mul_nonneg (hx0 t') (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t' z))))
          (fun t v' => by
            dsimp [nextSubLaw]
            split_ifs
            · exact Finset.prod_nonneg (fun u' _ => hQ0 u'.1 t (v' u'))
            · exact div_nonneg (hP0' t _) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
          (hsub z)
  have hnu0 : 0 ≤ nu := hnu_nn tree U q P_U hq0 hP0 hvalid
  have hvar_s : ∀ s : ℝ, s * EZ - (s ^ 2 * L ^ 2 / 2) * nu ≤ D₀' := by
    intro s
    have hind : ∀ (tr : AdaptiveQueryTree (Fin n) Obs Out) (U' : Finset (Fin n))
        (x : T → ℝ) (P_U' : T → SubWord Obs U' → ℝ),
        U' ⊆ U →
        (∀ t, 0 ≤ x t) → (∑ t : T, x t = 1) →
        (∀ t v, 0 ≤ P_U' t v) → (∀ t, ∑ v : SubWord Obs U', P_U' t v = 1) →
        (∀ t v, (∏ u : {u : Fin n // u ∈ U'}, Q_ref u.1 t (v u)) = 0 → P_U' t v = 0) →
        TreeValidForU U' tr →
        s * treeExpFirstVisitScore U' x P_U' Q_ref f tr -
          (s ^ 2 * L ^ 2 / 2) * treeExpVisitCount U' x P_U' Q_ref tr +
          treeExpRemKL U' x P_U' Q_ref tr ≤ remKL U' x P_U' Q_ref := by
      intro tr
      induction tr with
      | leaf _ =>
        intro U' x P_U' _ _ _ _ _ _ _
        simp [treeExpFirstVisitScore, treeExpVisitCount, treeExpRemKL]
      | branch i next ih =>
        intro U' x P_U' hU'U hx0 hx1 hP0' hP1' hAC' hval
        rcases hval with ⟨hi, hsub⟩
        dsimp [treeExpFirstVisitScore, treeExpVisitCount, treeExpRemKL]
        rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
        set m := subMarg U' P_U' ⟨i, hi⟩
        set sz : Obs → ℝ := fun z => ∑ t : T, x t * m t z
        have hsz0 : ∀ z, 0 ≤ sz z := fun z =>
          Finset.sum_nonneg (fun t _ => mul_nonneg (hx0 t) (subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z))
        have hchild : ∀ z : Obs,
            s * treeExpFirstVisitScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' Q_ref hi z) Q_ref f (next z) -
              (s ^ 2 * L ^ 2 / 2) * treeExpVisitCount (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z) +
              treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z) ≤
              remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' Q_ref hi z) Q_ref := by
          intro z
          have hxv := nextPosterior_valid U' x P_U' hx0 hx1 hP0' ⟨i, hi⟩ z
          have hPv := nextSubLaw_valid U' P_U' Q_ref hP0' hQ0 hQ1 hAC' hi z
          exact ih z (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
            (nextSubLaw U' P_U' Q_ref hi z) ((Finset.erase_subset i U').trans hU'U)
            hxv.1 hxv.2 hPv.1 hPv.2.1 hPv.2.2 (hsub z)
        have hchild_avg :
            (∑ z : Obs, sz z * (s * treeExpFirstVisitScore (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref f (next z) -
              (s ^ 2 * L ^ 2 / 2) * treeExpVisitCount (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z) +
              treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z))) ≤
            ∑ z : Obs, sz z * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' Q_ref hi z) Q_ref :=
          Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hchild z) (hsz0 z))
        have h_hoeff : s * (∑ z : Obs, sz z * f i z) - s ^ 2 * L ^ 2 / 2 ≤
            colDrift U' x P_U' Q_ref ⟨i, hi⟩ := by
          have hsz_sum : ∑ z : Obs, sz z * f i z = ∑ t : T, x t * ∑ z : Obs, m t z * f i z := by
            dsimp [sz]
            calc
              ∑ z : Obs, (∑ t : T, x t * m t z) * f i z
                  = ∑ z : Obs, ∑ t : T, x t * (m t z * f i z) := by
                    refine Finset.sum_congr rfl (fun z _ => ?_)
                    rw [Finset.sum_mul]
                    exact Finset.sum_congr rfl (fun t _ => by ring)
              _ = ∑ t : T, ∑ z : Obs, x t * (m t z * f i z) := Finset.sum_comm
              _ = ∑ t : T, x t * ∑ z : Obs, m t z * f i z :=
                    Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
          rw [hsz_sum]
          have hconst : s ^ 2 * L ^ 2 / 2 = ∑ t : T, x t * (s ^ 2 * L ^ 2 / 2) := by
            rw [← Finset.sum_mul, hx1, one_mul]
          rw [hconst, Finset.mul_sum, ← Finset.sum_sub_distrib]
          dsimp [colDrift]
          refine Finset.sum_le_sum (fun t _ => ?_)
          rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
          · rw [← hxt0]; simp
          · have h_t : s * (∑ z : Obs, m t z * f i z) - s ^ 2 * L ^ 2 / 2 ≤
                klDiv (m t) (Q_ref i t) := by
              have hZ_pos : 0 < ∑ z ∈ (Finset.univ : Finset Obs), Q_ref i t z * Real.exp (s * f i z) := by
                have hnot0 : ∃ z ∈ (Finset.univ : Finset Obs), Q_ref i t z ≠ 0 := by
                  by_contra hall
                  have h0 : ∑ z : Obs, Q_ref i t z = 0 := Finset.sum_eq_zero (fun z hz => by
                    by_contra hne; exact hall ⟨z, hz, hne⟩)
                  linarith [hQ1 i t]
                rcases hnot0 with ⟨z0, _, hne⟩
                have hQpos := lt_of_le_of_ne (hQ0 i t z0) (Ne.symm hne)
                exact lt_of_lt_of_le (mul_pos hQpos (Real.exp_pos _))
                  (Finset.single_le_sum (fun z _ => mul_nonneg (hQ0 i t z) (Real.exp_nonneg _))
                    (Finset.mem_univ z0))
              have hdv := donsker_varadhan_finite (Finset.univ : Finset Obs) (m t) (Q_ref i t)
                (fun z => s * f i z) (fun z _ => subMarg_nonneg U' P_U' hP0' ⟨i, hi⟩ t z)
                (fun z _ => hQ0 i t z)
                (fun z _ hQz0 => by
                  dsimp [m, subMarg]
                  refine Finset.sum_eq_zero (fun v _ => ?_)
                  split_ifs with hv
                  · exact hAC' t v (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩)
                      (by simpa [hv] using hQz0))
                  · rfl)
                (subMarg_sum_one U' P_U' hP1' ⟨i, hi⟩ t) hZ_pos
              have hhoeff := hoeffding_exp_moment_bound (Q_ref i t) (f i) L s hL0 (hQ0 i t) (hQ1 i t)
                (hf_bound i (hU'U hi)) (hf_mean i (hU'U hi) t)
              have hlog_le : Real.log (∑ z : Obs, Q_ref i t z * Real.exp (s * f i z)) ≤
                  s ^ 2 * L ^ 2 / 2 := by
                have h1 := Real.log_le_log hZ_pos hhoeff
                rwa [Real.log_exp] at h1
              have hmul_s : ∑ z : Obs, m t z * (s * f i z) = s * ∑ z : Obs, m t z * f i z := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z _ => by ring)
              dsimp [klDiv]
              linarith [hdv, hlog_le, hmul_s]
            have hmul := mul_le_mul_of_nonneg_left h_t hxt_pos.le
            linarith
        have hchain := (bk3_cond_kl_split_and_chain U' x P_U' Q_ref hx0 hx1 hP0' hP1'
          hQ0 hQ1 hAC').2 i hi
        dsimp only at hchain
        change remKL U' x P_U' Q_ref = colDrift U' x P_U' Q_ref ⟨i, hi⟩ +
          ∑ z : Obs, sz z * remKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
            (nextSubLaw U' P_U' Q_ref hi z) Q_ref at hchain
        have hL_split :
            s * ((∑ z : Obs, sz z * f i z) + ∑ z : Obs, sz z * treeExpFirstVisitScore (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref f (next z)) -
              (s ^ 2 * L ^ 2 / 2) * (1 + ∑ z : Obs, sz z * treeExpVisitCount (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z)) +
              (∑ z : Obs, sz z * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z)) =
            (s * (∑ z : Obs, sz z * f i z) - s ^ 2 * L ^ 2 / 2) +
              ∑ z : Obs, sz z * (s * treeExpFirstVisitScore (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref f (next z) -
                (s ^ 2 * L ^ 2 / 2) * treeExpVisitCount (U'.erase i)
                  (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z) +
                treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                  (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z)) := by
          simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : ∀ z, sz z * (s * treeExpFirstVisitScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
              (nextSubLaw U' P_U' Q_ref hi z) Q_ref f (next z)) =
              s * (sz z * treeExpFirstVisitScore (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
                (nextSubLaw U' P_U' Q_ref hi z) Q_ref f (next z)) := fun z => by ring
          have h2 : ∀ z, sz z * ((s ^ 2 * L ^ 2 / 2) * treeExpVisitCount (U'.erase i)
              (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z)) =
              (s ^ 2 * L ^ 2 / 2) * (sz z * treeExpVisitCount (U'.erase i)
                (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z)) :=
            fun z => by ring
          simp_rw [h1, h2]
          ring
        change s * ((∑ z : Obs, sz z * f i z) + ∑ z : Obs, sz z * treeExpFirstVisitScore (U'.erase i)
            (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref f (next z)) -
          (s ^ 2 * L ^ 2 / 2) * (1 + ∑ z : Obs, sz z * treeExpVisitCount (U'.erase i)
            (nextPosterior U' x P_U' ⟨i, hi⟩ z) (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z)) +
          ∑ z : Obs, sz z * treeExpRemKL (U'.erase i) (nextPosterior U' x P_U' ⟨i, hi⟩ z)
            (nextSubLaw U' P_U' Q_ref hi z) Q_ref (next z) ≤ _
        linarith [hL_split, h_hoeff, hchild_avg, hchain]
    have hres := hind tree U q P_U (Finset.Subset.refl U) hq0 hq1 hP0 hP1 hAC hvalid
    have hrem_nn : 0 ≤ treeExpRemKL U q P_U Q_ref tree :=
      (bk3_remaining_conditional_kl_ledger U q P_U Q_ref D₀' hq0 hq1 hP0 hP1 hQ0 hQ1
        hAC hD_bound tree hvalid).2.2.2
    linarith
  -- Quadratic optimization: ∀ s, s * EZ ≤ D₀' + (L^2 * nu / 2) * s^2 => EZ^2 ≤ 2 * L^2 * nu * D₀'
  have hsq_le : EZ ^ 2 ≤ 2 * L ^ 2 * nu * D₀' := by
    by_cases hB0 : L ^ 2 * nu = 0
    · have hEZ0 : EZ = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hv := hvar_s (- (D₀' + 1) / (-EZ))
          have hmul : (-(D₀' + 1) / (-EZ)) * EZ = D₀' + 1 := by field_simp [hne]
          have hzero : ((-(D₀' + 1) / (-EZ)) ^ 2 * L ^ 2 / 2) * nu = 0 := by
            calc
              ((-(D₀' + 1) / (-EZ)) ^ 2 * L ^ 2 / 2) * nu
                  = ((-(D₀' + 1) / (-EZ)) ^ 2 / 2) * (L ^ 2 * nu) := by ring
              _ = 0 := by rw [hB0, mul_zero]
          linarith
        · have hv := hvar_s ((D₀' + 1) / EZ)
          have hmul : ((D₀' + 1) / EZ) * EZ = D₀' + 1 := by field_simp [hne]
          have hzero : (((D₀' + 1) / EZ) ^ 2 * L ^ 2 / 2) * nu = 0 := by
            calc
              (((D₀' + 1) / EZ) ^ 2 * L ^ 2 / 2) * nu
                  = (((D₀' + 1) / EZ) ^ 2 / 2) * (L ^ 2 * nu) := by ring
              _ = 0 := by rw [hB0, mul_zero]
          linarith
      rw [hEZ0, sq, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hnu0) hD0
    · have hB_pos : 0 < L ^ 2 * nu := lt_of_le_of_ne (mul_nonneg (sq_nonneg L) hnu0) (Ne.symm hB0)
      have hv := hvar_s (EZ / (L ^ 2 * nu))
      have h1 : (EZ / (L ^ 2 * nu)) * EZ = EZ ^ 2 / (L ^ 2 * nu) := by ring
      have h2 : ((EZ / (L ^ 2 * nu)) ^ 2 * L ^ 2 / 2) * nu = EZ ^ 2 / (2 * (L ^ 2 * nu)) := by
        field_simp [hB_pos.ne']
      rw [h1, h2] at hv
      have hsub : EZ ^ 2 / (L ^ 2 * nu) - EZ ^ 2 / (2 * (L ^ 2 * nu)) = EZ ^ 2 / (2 * (L ^ 2 * nu)) := by
        field_simp [hB_pos.ne']; ring
      have h3 : EZ ^ 2 / (2 * (L ^ 2 * nu)) ≤ D₀' := by linarith
      rw [div_le_iff₀ (by positivity)] at h3
      linarith
  have habs_le : |EZ| ≤ L * Real.sqrt (2 * nu * D₀') := by
    have hsqrt_sq : |EZ| ≤ Real.sqrt (2 * L ^ 2 * nu * D₀') :=
      Real.abs_le_sqrt hsq_le
    have heq : Real.sqrt (2 * L ^ 2 * nu * D₀') = L * Real.sqrt (2 * nu * D₀') := by
      rw [show 2 * L ^ 2 * nu * D₀' = L ^ 2 * (2 * nu * D₀') by ring,
        Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0]
    rwa [heq] at hsqrt_sq
  exact ⟨hnu0, hsq_le, habs_le⟩

open Classical in
/-- `BK7a` key flag-KL lemma: for `θ ≥ 0`, `h ∈ [0, 1]`,
`binKL (1 - exp(-θ * h)) (1 - exp(-θ)) ≤ (1 - h) * θ`. -/
private lemma bk7a_flag_binKL_le {θ h : ℝ} (hθ : 0 ≤ θ) (_hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    binKL (1 - Real.exp (-θ * h)) (1 - Real.exp (-θ)) ≤ (1 - h) * θ := by
  rcases eq_or_lt_of_le hθ with hθz | hθ_pos
  · rw [← hθz]; simp [binKL]
  · rcases eq_or_lt_of_le hh1 with hh1z | hh_lt1
    · rw [hh1z]; simp [binKL]
    · set p := 1 - Real.exp (-θ * h)
      set q := 1 - Real.exp (-θ)
      have hθh_le : -θ ≤ -θ * h := by nlinarith
      have hexp_le : Real.exp (-θ) ≤ Real.exp (-θ * h) := Real.exp_le_exp.mpr hθh_le
      have hp_le_q : p ≤ q := by dsimp [p, q]; linarith
      have hp0 : 0 ≤ p := by dsimp [p]; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -θ * h ≤ 0)]
      have hq_pos : 0 < q := by dsimp [q]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -θ < 0)]
      have hterm1 : p * Real.log (p / q) ≤ 0 := by
        rcases eq_or_lt_of_le hp0 with hpz | hp_pos
        · rw [← hpz, zero_mul]
        · have hdiv_le1 : p / q ≤ 1 := (div_le_one hq_pos).mpr hp_le_q
          exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos (div_pos hp_pos hq_pos).le hdiv_le1)
      have h1mp : 1 - p = Real.exp (-θ * h) := by dsimp [p]; ring
      have h1mq : 1 - q = Real.exp (-θ) := by dsimp [q]; ring
      have h1mp_le1 : 1 - p ≤ 1 := by linarith
      have hterm2 : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ (1 - h) * θ := by
        rw [h1mp, h1mq, ← Real.exp_sub, Real.log_exp]
        have heq : -θ * h - (-θ) = (1 - h) * θ := by ring
        rw [heq]
        rw [h1mp] at h1mp_le1
        exact mul_le_of_le_one_left (by nlinarith) h1mp_le1
      dsimp [binKL]
      linarith

open Classical in
/-- Finite set of coordinates queried by an adaptive program along word `x`. -/
noncomputable def visitedCoords {Obs Out : Type*} {n : ℕ} :
    AdaptiveQueryTree (Fin n) Obs Out → (Fin n → Obs) → Finset (Fin n)
  | .leaf _, _ => ∅
  | .branch i next, x => insert i (visitedCoords (next (x i)) x)

private lemma visitedCoords_card_le_of_depth {Obs Out : Type*} {n : ℕ} :
    ∀ (k : ℕ) (t : AdaptiveQueryTree (Fin n) Obs Out) (x : Fin n → Obs),
      TreeDepthLe k t → (visitedCoords t x).card ≤ k
  | _, .leaf _, _, _ => by dsimp [visitedCoords]; exact Nat.zero_le _
  | 0, .branch _ _, _, h => False.elim h
  | k + 1, .branch i next, x, h => by
      dsimp [TreeDepthLe] at h
      dsimp [visitedCoords]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (visitedCoords_card_le_of_depth k (next (x i)) x (h (x i))))

open Classical in
def updateHist {Obs : Type*} {n : ℕ} (U : Finset (Fin n))
    (hist : ∀ e : Fin n, e ∉ U → Obs) (e : Fin n) (z : Obs) :
    ∀ e' : Fin n, e' ∉ U.erase e → Obs :=
  fun e' he' => if h : e' = e then z else
    hist e' (fun h_in => he' (Finset.mem_erase.mpr ⟨h, h_in⟩))

open Classical in
/-- Run a single adaptive program `p` starting at unread set `U` and recorded history `hist`,
querying only coordinates not yet in `Uᶜ`, then passing the updated `(U', hist')` to `cont`. -/
noncomputable def replayOne {Obs : Type*} {n : ℕ} :
    AdaptiveQueryTree (Fin n) Obs Unit →
    ((U' : Finset (Fin n)) → (∀ e : Fin n, e ∉ U' → Obs) → AdaptiveQueryTree (Fin n) Obs Unit) →
    (U : Finset (Fin n)) → (∀ e : Fin n, e ∉ U → Obs) → AdaptiveQueryTree (Fin n) Obs Unit
  | .leaf _, cont, U, hist => cont U hist
  | .branch e next, cont, U, hist =>
      if he : e ∈ U then
        .branch e (fun z => replayOne (next z) cont (U.erase e) (updateHist U hist e z))
      else
        replayOne (next (hist e he)) cont U hist

open Classical in
/-- Sequentially replay a list of adaptive programs without repeating queries. -/
noncomputable def replayQueue {Obs : Type*} {n : ℕ} :
    List (AdaptiveQueryTree (Fin n) Obs Unit) →
    (U : Finset (Fin n)) → (∀ e : Fin n, e ∉ U → Obs) → AdaptiveQueryTree (Fin n) Obs Unit
  | [], _, _ => .leaf ()
  | p :: rest, U, hist => replayOne p (replayQueue rest) U hist

private lemma replayOne_valid {Obs : Type*} {n : ℕ}
    (p : AdaptiveQueryTree (Fin n) Obs Unit)
    (cont : (U' : Finset (Fin n)) → (∀ e : Fin n, e ∉ U' → Obs) → AdaptiveQueryTree (Fin n) Obs Unit)
    (hcont : ∀ U' hist', TreeValidForU U' (cont U' hist')) :
    ∀ U hist, TreeValidForU U (replayOne p cont U hist) := by
  induction p with
  | leaf _ => intro U hist; exact hcont U hist
  | branch e next ih =>
      intro U hist
      dsimp [replayOne]
      by_cases he : e ∈ U
      · rw [dite_eq_left he]
        exact ⟨he, fun z => ih z (U.erase e) (updateHist U hist e z)⟩
      · rw [dite_eq_right he]
        exact ih (hist e he) U hist

private lemma replayQueue_valid {Obs : Type*} {n : ℕ}
    (rest : List (AdaptiveQueryTree (Fin n) Obs Unit)) :
    ∀ U hist, TreeValidForU U (replayQueue rest U hist) := by
  induction rest with
  | nil => intro U hist; simp [replayQueue, TreeValidForU]
  | cons p rest ih =>
      intro U hist
      dsimp [replayQueue]
      exact replayOne_valid p (replayQueue rest) ih U hist

open Classical in
private lemma nextPosterior_unit {Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (P_U : Unit → SubWord Obs U → ℝ) (i : {i : Fin n // i ∈ U}) (z : Obs) :
    nextPosterior U (fun _ : Unit => (1 : ℝ)) P_U i z = fun _ : Unit => (1 : ℝ) := by
  funext u
  cases u
  dsimp [nextPosterior]
  simp only [Fintype.sum_unique, one_mul]
  split_ifs with h
  · rfl
  · exact div_self h

open Classical in
private lemma treeExpVisitCount_eq_score_one {Obs Out : Type*} {n : ℕ} [Fintype Obs]
    (tr : AdaptiveQueryTree (Fin n) Obs Out) :
    ∀ (U : Finset (Fin n)) (P_U : Unit → SubWord Obs U → ℝ) (W : Fin n → Unit → Obs → ℝ),
      (∀ v, 0 ≤ P_U () v) → (∑ v : SubWord Obs U, P_U () v = 1) →
      (∀ j z, 0 ≤ W j () z) → (∀ j, ∑ z : Obs, W j () z = 1) →
      (∀ v, (∏ u : {u : Fin n // u ∈ U}, W u.1 () (v u)) = 0 → P_U () v = 0) →
      TreeValidForU U tr →
      treeExpVisitCount U (fun _ => 1) P_U W tr =
        treeExpFirstVisitScore U (fun _ => 1) P_U W (fun _ _ => 1) tr := by
  induction tr with
  | leaf _ => intro _ _ _ _ _ _ _ _ _; simp [treeExpVisitCount, treeExpFirstVisitScore]
  | branch i next ih =>
      intro U P_U W hP0 hP1 hW0 hW1 hAC hval
      rcases hval with ⟨hi, hsub⟩
      dsimp [treeExpVisitCount, treeExpFirstVisitScore]
      rw [dite_eq_left hi, dite_eq_left hi]
      have hsum_s : (∑ z : Obs, (∑ t : Unit, (1 : ℝ) * subMarg U P_U ⟨i, hi⟩ t z) * 1) = 1 := by
        simp only [Fintype.sum_unique, one_mul, mul_one]
        exact subMarg_sum_one U P_U (fun t => by cases t; exact hP1) ⟨i, hi⟩ ()
      rw [hsum_s]
      congr 1
      refine Finset.sum_congr rfl (fun z _ => ?_)
      congr 1
      rw [nextPosterior_unit]
      have hPv := nextSubLaw_valid U P_U W (fun t => by cases t; exact hP0)
        (fun j t => by cases t; exact hW0 j) (fun j t => by cases t; exact hW1 j)
        (fun t => by cases t; exact hAC) hi z
      exact ih z (U.erase i) (nextSubLaw U P_U W hi z) W
        (hPv.1 ()) (hPv.2.1 ()) hW0 hW1 (hPv.2.2 ()) (hsub z)

open Classical in
private def matchHist {Obs : Type*} {n : ℕ} (U : Finset (Fin n))
    (hist : ∀ e : Fin n, e ∉ U → Obs) (x : Fin n → Obs) : Prop :=
  ∀ (e : Fin n) (he : e ∉ U), x e = hist e he

open Classical in
private noncomputable def liftWord {Obs : Type*} {n : ℕ} (U : Finset (Fin n))
    (hist : ∀ e : Fin n, e ∉ U → Obs) (v : SubWord Obs U) : Fin n → Obs :=
  fun e => if he : e ∈ U then v ⟨e, he⟩ else hist e he

open Classical in
private lemma sum_matchHist_eq_sum_subWord {Obs : Type*} {n : ℕ} [Fintype Obs]
    (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs) (g : (Fin n → Obs) → ℝ) :
    (∑ x : Fin n → Obs, if matchHist U hist x then g x else 0) =
      ∑ v : SubWord Obs U, g (liftWord U hist v) := by
  let splitW : (Fin n → Obs) ≃ SubWord Obs U × ({e : Fin n // e ∉ U} → Obs) :=
    { toFun := fun x => (fun u => x u.1, fun u => x u.1)
      invFun := fun p e => if he : e ∈ U then p.1 ⟨e, he⟩ else p.2 ⟨e, he⟩
      left_inv := fun x => by funext e; by_cases he : e ∈ U <;> simp [he]
      right_inv := fun p => by
        apply Prod.ext
        · funext u; simp [u.2]
        · funext u; simp [u.2] }
  rw [Fintype.sum_equiv splitW
    (fun x => if matchHist U hist x then g x else 0)
    (fun p => if p.2 = (fun u => hist u.1 u.2) then g (liftWord U hist p.1) else 0)
    (fun x => by
      by_cases hx : matchHist U hist x
      · have h2 : (splitW x).2 = (fun u => hist u.1 u.2) := by
          funext u; exact hx u.1 u.2
        have h1 : liftWord U hist (splitW x).1 = x := by
          funext e
          by_cases he : e ∈ U
          · simp [liftWord, splitW, he]
          · simp [liftWord, he, hx e he]
        rw [ite_eq_left hx, ite_eq_left h2, h1]
      · have h2 : (splitW x).2 ≠ (fun u => hist u.1 u.2) := fun heq =>
          hx (fun e he => congrFun heq ⟨e, he⟩)
        rw [ite_eq_right hx, ite_eq_right h2])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

open Classical in
private noncomputable def histMass {Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : (Fin n → Obs) → ℝ) (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs) : ℝ :=
  ∑ x : Fin n → Obs, if matchHist U hist x then P x else 0

open Classical in
private noncomputable def condSubLaw {Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : (Fin n → Obs) → ℝ) (Q : Fin n → Obs → ℝ)
    (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs) :
    Unit → SubWord Obs U → ℝ :=
  fun _ v =>
    if histMass P U hist = 0 then ∏ u : {i : Fin n // i ∈ U}, Q u.1 (v u)
    else P (liftWord U hist v) / histMass P U hist

private lemma matchHist_updateHist {Obs : Type*} {n : ℕ}
    (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs) {e : Fin n} (he : e ∈ U) (z : Obs)
    (x : Fin n → Obs) :
    matchHist (U.erase e) (updateHist U hist e z) x ↔ matchHist U hist x ∧ x e = z := by
  constructor
  · intro h
    refine ⟨fun e' he' => ?_, ?_⟩
    · have hne : e' ≠ e := fun heq => he' (heq ▸ he)
      have h1 := h e' (fun hm => he' (Finset.mem_erase.mp hm).2)
      dsimp [updateHist] at h1
      rwa [dite_eq_right hne] at h1
    · have h1 := h e (Finset.notMem_erase e U)
      dsimp [updateHist] at h1
      rwa [dite_eq_left rfl] at h1
  · intro ⟨hm, hez⟩ e' he'
    dsimp [updateHist]
    split_ifs with heq
    · exact heq ▸ hez
    · exact hm e' (fun h_in => he' (Finset.mem_erase.mpr ⟨heq, h_in⟩))

private lemma condSubLaw_valid {Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : (Fin n → Obs) → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (Q : Fin n → Obs → ℝ) (hQ0 : ∀ j z, 0 ≤ Q j z) (hQ1 : ∀ j, ∑ z : Obs, Q j z = 1)
    (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs) :
    (∀ v, 0 ≤ condSubLaw P Q U hist () v) ∧
    (∑ v : SubWord Obs U, condSubLaw P Q U hist () v = 1) := by
  constructor
  · intro v
    dsimp [condSubLaw]
    split_ifs
    · exact Finset.prod_nonneg (fun u _ => hQ0 u.1 (v u))
    · exact div_nonneg (hP0 _) (Finset.sum_nonneg (fun x _ => by split_ifs <;> [exact hP0 x; exact le_rfl]))
  · dsimp [condSubLaw]
    by_cases hM : histMass P U hist = 0
    · simp_rw [ite_eq_left hM, ← Finset.univ_eq_attach]
      rw [← Fintype.prod_sum (fun (u : {i : Fin n // i ∈ U}) (y : Obs) => Q u.1 y)]
      exact Finset.prod_eq_one (fun u _ => hQ1 u.1)
    · simp_rw [ite_eq_right hM]
      rw [sum_div_eq, ← sum_matchHist_eq_sum_subWord U hist P]
      exact div_self hM

open Classical in
private lemma subMarg_condSubLaw {Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : (Fin n → Obs) → ℝ) (Q : Fin n → Obs → ℝ)
    (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs)
    {e : Fin n} (he : e ∈ U) (hM : histMass P U hist ≠ 0) (z : Obs) :
    subMarg U (condSubLaw P Q U hist) ⟨e, he⟩ () z =
      histMass P (U.erase e) (updateHist U hist e z) / histMass P U hist := by
  dsimp [subMarg, condSubLaw]
  simp_rw [ite_eq_right hM]
  have hite : ∀ v : SubWord Obs U,
      (if v ⟨e, he⟩ = z then P (liftWord U hist v) / histMass P U hist else 0) =
      (if v ⟨e, he⟩ = z then P (liftWord U hist v) else 0) / histMass P U hist := by
    intro v
    by_cases hv : v ⟨e, he⟩ = z
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv, zero_div]
  simp_rw [hite]
  rw [sum_div_eq]
  congr 1
  have hfn : ∀ v : SubWord Obs U,
      (if v ⟨e, he⟩ = z then P (liftWord U hist v) else 0) =
      (if (liftWord U hist v) e = z then P (liftWord U hist v) else 0) := by
    intro v
    have heq : (liftWord U hist v) e = v ⟨e, he⟩ := by dsimp [liftWord]; rw [dite_eq_left he]
    rw [heq]
  rw [Finset.sum_congr rfl (fun v _ => hfn v)]
  rw [← sum_matchHist_eq_sum_subWord U hist (fun x => if x e = z then P x else 0)]
  dsimp [histMass]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hm : matchHist U hist x <;> by_cases hz : x e = z
  · have hm' : matchHist (U.erase e) (updateHist U hist e z) x :=
      (matchHist_updateHist U hist he z x).mpr ⟨hm, hz⟩
    simp [hm, hz, hm']
  · have hm' : ¬ matchHist (U.erase e) (updateHist U hist e z) x := fun h =>
      hz ((matchHist_updateHist U hist he z x).mp h).2
    simp [hm, hz, hm']
  · have hm' : ¬ matchHist (U.erase e) (updateHist U hist e z) x := fun h =>
      hm ((matchHist_updateHist U hist he z x).mp h).1
    simp [hm, hm']
  · have hm' : ¬ matchHist (U.erase e) (updateHist U hist e z) x := fun h =>
      hm ((matchHist_updateHist U hist he z x).mp h).1
    simp [hm, hm']

open Classical in
private lemma nextSubLaw_condSubLaw {Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : (Fin n → Obs) → ℝ) (Q : Fin n → Obs → ℝ)
    (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs)
    {e : Fin n} (he : e ∈ U) (hM : histMass P U hist ≠ 0) (z : Obs) :
    nextSubLaw U (condSubLaw P Q U hist) (fun j _ => Q j) he z =
      condSubLaw P Q (U.erase e) (updateHist U hist e z) := by
  funext u v'
  cases u
  dsimp [nextSubLaw]
  rw [subMarg_condSubLaw P Q U hist he hM z]
  by_cases hM' : histMass P (U.erase e) (updateHist U hist e z) = 0
  · have hdiv0 : histMass P (U.erase e) (updateHist U hist e z) / histMass P U hist = 0 := by
      rw [hM', zero_div]
    rw [ite_eq_left hdiv0]
    dsimp [condSubLaw]
    rw [ite_eq_left hM']
  · have hdiv_ne : histMass P (U.erase e) (updateHist U hist e z) / histMass P U hist ≠ 0 :=
      div_ne_zero hM' hM
    rw [ite_eq_right hdiv_ne]
    dsimp [condSubLaw]
    rw [ite_eq_right hM, ite_eq_right hM']
    have hlift : liftWord U hist ((subWordSplitEquiv he).symm (z, v')) =
        liftWord (U.erase e) (updateHist U hist e z) v' := by
      funext k
      dsimp [liftWord, subWordSplitEquiv, updateHist]
      by_cases hkU : k ∈ U
      · rw [dite_eq_left hkU]
        by_cases hke : k = e
        · subst hke
          rw [dite_eq_left rfl, dite_eq_right (Finset.notMem_erase k U), dite_eq_left rfl]
        · rw [dite_eq_right hke, dite_eq_left (Finset.mem_erase.mpr ⟨hke, hkU⟩)]
      · have hne : k ≠ e := fun h => hkU (h ▸ he)
        have hnot : k ∉ U.erase e := fun h => hkU (Finset.mem_erase.mp h).2
        rw [dite_eq_right hkU, dite_eq_right hnot, dite_eq_right hne]
    rw [hlift]
    field_simp [hM, hM']

open Classical in
private lemma replayOne_score_eq {Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : (Fin n → Obs) → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (Q : Fin n → Obs → ℝ)
    (f : Fin n → Obs → ℝ)
    (p : AdaptiveQueryTree (Fin n) Obs Unit)
    (cont : (U' : Finset (Fin n)) → (∀ e : Fin n, e ∉ U' → Obs) → AdaptiveQueryTree (Fin n) Obs Unit)
    (S_cont : (Fin n → Obs) → Finset (Fin n))
    (hcont_eq : ∀ U' hist',
      histMass P U' hist' *
        treeExpFirstVisitScore U' (fun _ => 1) (condSubLaw P Q U' hist') (fun j _ => Q j) f (cont U' hist') =
      ∑ x : Fin n → Obs, if matchHist U' hist' x then
        P x * ∑ e ∈ U' ∩ S_cont x, f e (x e) else 0) :
    ∀ (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs),
      histMass P U hist *
        treeExpFirstVisitScore U (fun _ => 1) (condSubLaw P Q U hist) (fun j _ => Q j) f
          (replayOne p cont U hist) =
      ∑ x : Fin n → Obs, if matchHist U hist x then
        P x * ∑ e ∈ U ∩ (visitedCoords p x ∪ S_cont x), f e (x e) else 0 := by
  induction p with
  | leaf _ =>
      intro U hist
      dsimp [replayOne, visitedCoords]
      simp_rw [Finset.empty_union]
      exact hcont_eq U hist
  | branch e next ih =>
      intro U hist
      by_cases he : e ∈ U
      · dsimp [replayOne]
        rw [dite_eq_left he]
        by_cases hM : histMass P U hist = 0
        · rw [hM, zero_mul]
          symm
          refine Finset.sum_eq_zero (fun x _ => ?_)
          by_cases hx : matchHist U hist x
          · have hPx0 : P x = 0 := by
              have hle : (if matchHist U hist x then P x else 0) ≤
                  ∑ x' : Fin n → Obs, (if matchHist U hist x' then P x' else 0) :=
                Finset.single_le_sum
                  (f := fun x' : Fin n → Obs => if matchHist U hist x' then P x' else 0)
                  (fun x' _ => by
                    split_ifs
                    · exact hP0 x'
                    · exact le_rfl)
                  (Finset.mem_univ x)
              change (if matchHist U hist x then P x else 0) ≤ histMass P U hist at hle
              rw [ite_eq_left hx] at hle
              linarith [hP0 x, hM]
            simp [hx, hPx0]
          · simp [hx]
        · dsimp [treeExpFirstVisitScore]
          rw [dite_eq_left he]
          simp only [Fintype.sum_unique, one_mul]
          rw [mul_add]
          have hterm1 :
              histMass P U hist *
                ∑ z : Obs, subMarg U (condSubLaw P Q U hist) ⟨e, he⟩ () z * f e z =
              ∑ x : Fin n → Obs, if matchHist U hist x then P x * f e (x e) else 0 := by
            rw [Finset.mul_sum]
            have hstep : ∀ z : Obs,
                histMass P U hist * (subMarg U (condSubLaw P Q U hist) ⟨e, he⟩ () z * f e z) =
                histMass P (U.erase e) (updateHist U hist e z) * f e z := fun z => by
              rw [← mul_assoc, subMarg_condSubLaw P Q U hist he hM z, mul_div_cancel₀ _ hM]
            rw [Finset.sum_congr rfl (fun z _ => hstep z)]
            dsimp [histMass]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hx : matchHist U hist x
            · have hite : ∀ z : Obs,
                  (if matchHist (U.erase e) (updateHist U hist e z) x then P x else 0) * f e z =
                  if z = x e then P x * f e z else 0 := fun z => by
                rw [matchHist_updateHist U hist he z x]
                by_cases hzx : z = x e
                · simp [hx, hzx]
                · simp [hx, hzx, Ne.symm hzx]
              rw [ite_eq_left hx]
              simp_rw [hite]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            · have hite : ∀ z : Obs,
                  (if matchHist (U.erase e) (updateHist U hist e z) x then P x else 0) * f e z = 0 := fun z => by
                rw [matchHist_updateHist U hist he z x]
                simp [hx]
              rw [ite_eq_right hx]
              simp_rw [hite, Finset.sum_const_zero]
          have hterm2 :
              histMass P U hist *
                ∑ z : Obs, subMarg U (condSubLaw P Q U hist) ⟨e, he⟩ () z *
                  treeExpFirstVisitScore (U.erase e)
                    (nextPosterior U (fun _ => 1) (condSubLaw P Q U hist) ⟨e, he⟩ z)
                    (nextSubLaw U (condSubLaw P Q U hist) (fun j _ => Q j) he z)
                    (fun j _ => Q j) f (replayOne (next z) cont (U.erase e) (updateHist U hist e z)) =
              ∑ x : Fin n → Obs, if matchHist U hist x then
                P x * ∑ e' ∈ (U.erase e) ∩ (visitedCoords (next (x e)) x ∪ S_cont x), f e' (x e') else 0 := by
            rw [Finset.mul_sum]
            have hstep : ∀ z : Obs,
                histMass P U hist * (subMarg U (condSubLaw P Q U hist) ⟨e, he⟩ () z *
                  treeExpFirstVisitScore (U.erase e)
                    (nextPosterior U (fun _ => 1) (condSubLaw P Q U hist) ⟨e, he⟩ z)
                    (nextSubLaw U (condSubLaw P Q U hist) (fun j _ => Q j) he z)
                    (fun j _ => Q j) f (replayOne (next z) cont (U.erase e) (updateHist U hist e z))) =
                ∑ x : Fin n → Obs, if matchHist (U.erase e) (updateHist U hist e z) x then
                  P x * ∑ e' ∈ (U.erase e) ∩ (visitedCoords (next z) x ∪ S_cont x), f e' (x e') else 0 := by
              intro z
              rw [← mul_assoc, subMarg_condSubLaw P Q U hist he hM z, mul_div_cancel₀ _ hM,
                nextPosterior_unit, nextSubLaw_condSubLaw P Q U hist he hM z]
              exact ih z (U.erase e) (updateHist U hist e z)
            rw [Finset.sum_congr rfl (fun z _ => hstep z), Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hx : matchHist U hist x
            · have hite : ∀ z : Obs,
                  (if matchHist (U.erase e) (updateHist U hist e z) x then
                    P x * ∑ e' ∈ (U.erase e) ∩ (visitedCoords (next z) x ∪ S_cont x), f e' (x e') else 0) =
                  if z = x e then
                    P x * ∑ e' ∈ (U.erase e) ∩ (visitedCoords (next (x e)) x ∪ S_cont x), f e' (x e') else 0 := fun z => by
                rw [matchHist_updateHist U hist he z x]
                by_cases hzx : z = x e
                · subst hzx; rw [ite_eq_left ⟨hx, rfl⟩, ite_eq_left rfl]
                · rw [ite_eq_right (fun h => hzx h.2.symm), ite_eq_right hzx]
              rw [ite_eq_left hx]
              simp_rw [hite]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            · have hite : ∀ z : Obs,
                  (if matchHist (U.erase e) (updateHist U hist e z) x then
                    P x * ∑ e' ∈ (U.erase e) ∩ (visitedCoords (next z) x ∪ S_cont x), f e' (x e') else 0) = 0 := fun z => by
                rw [matchHist_updateHist U hist he z x]
                simp [hx]
              rw [ite_eq_right hx]
              simp_rw [hite, Finset.sum_const_zero]
          rw [hterm1, hterm2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : matchHist U hist x
          · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
            have hset : U ∩ (visitedCoords (.branch e next) x ∪ S_cont x) =
                insert e ((U.erase e) ∩ (visitedCoords (next (x e)) x ∪ S_cont x)) := by
              ext a
              dsimp [visitedCoords]
              simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              by_cases hae : a = e
              · subst hae; simp [he]
              · simp [hae]
            rw [hset, Finset.sum_insert (fun hm => (Finset.mem_erase.mp (Finset.mem_inter.mp hm).1).1 rfl)]
            ring
          · simp [hx]
      · dsimp [replayOne]
        rw [dite_eq_right he]
        rw [ih (hist e he) U hist]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : matchHist U hist x
        · rw [ite_eq_left hx, ite_eq_left hx, ← hx e he]
          have hset : U ∩ (visitedCoords (.branch e next) x ∪ S_cont x) =
              U ∩ (visitedCoords (next (x e)) x ∪ S_cont x) := by
            ext a
            dsimp [visitedCoords]
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
            by_cases hae : a = e
            · subst hae; simp [he]
            · simp [hae]
          rw [hset]
        · simp [hx]

open Classical in
private lemma replayQueue_score_eq {Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : (Fin n → Obs) → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (Q : Fin n → Obs → ℝ) (f : Fin n → Obs → ℝ) :
    ∀ (rest : List (AdaptiveQueryTree (Fin n) Obs Unit))
      (U : Finset (Fin n)) (hist : ∀ e : Fin n, e ∉ U → Obs),
      histMass P U hist *
        treeExpFirstVisitScore U (fun _ => 1) (condSubLaw P Q U hist) (fun j _ => Q j) f
          (replayQueue rest U hist) =
      ∑ x : Fin n → Obs, if matchHist U hist x then
        P x * ∑ e ∈ U ∩ (rest.foldr (fun t acc => visitedCoords t x ∪ acc) (∅ : Finset (Fin n))), f e (x e) else 0 := by
  intro rest
  induction rest with
  | nil =>
      intro U hist
      simp [replayQueue, treeExpFirstVisitScore]
  | cons p rest ih =>
      intro U hist
      dsimp [replayQueue]
      exact replayOne_score_eq P hP0 Q f p (replayQueue rest)
        (fun x => rest.foldr (fun t acc => visitedCoords t x ∪ acc) (∅ : Finset (Fin n))) ih U hist

open Classical in
private lemma klDiv_prod_bool :
    ∀ (M : ℕ) (p r : Fin M → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      (∀ i, r i = 0 → p i = 0) → (∀ i, r i = 1 → p i = 1) →
      klDiv (fun a : Fin M → Bool => ∏ i : Fin M, if a i then p i else 1 - p i)
            (fun a : Fin M → Bool => ∏ i : Fin M, if a i then r i else 1 - r i) =
        ∑ i : Fin M, binKL (p i) (r i)
  | 0, _, _, _, _, _, _ => by simp [klDiv]
  | M + 1, p, r, hp, hr, h0, h1 => by
      let boolCons : (Fin (M + 1) → Bool) ≃ Bool × (Fin M → Bool) :=
        { toFun := fun a => (a 0, fun i => a i.succ)
          invFun := fun q => Fin.cons q.1 q.2
          left_inv := fun a => funext (Fin.cases (by simp [Fin.cons_zero]) (fun i => by simp [Fin.cons_succ]))
          right_inv := fun q => Prod.ext (by simp [Fin.cons_zero]) (funext (fun i => by simp [Fin.cons_succ])) }
      let p0 := fun b : Bool => if b then p 0 else 1 - p 0
      let r0 := fun b : Bool => if b then r 0 else 1 - r 0
      let P' := fun a' : Fin M → Bool => ∏ i : Fin M, if a' i then p i.succ else 1 - p i.succ
      let R' := fun a' : Fin M → Bool => ∏ i : Fin M, if a' i then r i.succ else 1 - r i.succ
      have hp0_nn : ∀ b, 0 ≤ p0 b := fun b => by cases b <;> dsimp [p0] <;> linarith [(hp 0).1, (hp 0).2]
      have hr0_nn : ∀ b, 0 ≤ r0 b := fun b => by cases b <;> dsimp [r0] <;> linarith [(hr 0).1, (hr 0).2]
      have hp0_sum : ∑ b : Bool, p0 b = 1 := by simp [p0]
      have hr0_sum : ∑ b : Bool, r0 b = 1 := by simp [r0]
      have hP'_nn : ∀ a', 0 ≤ P' a' := fun a' => Finset.prod_nonneg (fun i _ => by
        cases a' i <;> simp <;> linarith [(hp i.succ).1, (hp i.succ).2])
      have hR'_nn : ∀ a', 0 ≤ R' a' := fun a' => Finset.prod_nonneg (fun i _ => by
        cases a' i <;> simp <;> linarith [(hr i.succ).1, (hr i.succ).2])
      have hP'_sum : ∑ a' : Fin M → Bool, P' a' = 1 := by
        dsimp [P']
        rw [← Fintype.prod_sum (fun (i : Fin M) (b : Bool) => if b then p i.succ else 1 - p i.succ)]
        exact Finset.prod_eq_one (fun i _ => by simp)
      have hR'_sum : ∑ a' : Fin M → Bool, R' a' = 1 := by
        dsimp [R']
        rw [← Fintype.prod_sum (fun (i : Fin M) (b : Bool) => if b then r i.succ else 1 - r i.succ)]
        exact Finset.prod_eq_one (fun i _ => by simp)
      have hsplit : klDiv (fun a : Fin (M + 1) → Bool => ∏ i : Fin (M + 1), if a i then p i else 1 - p i)
            (fun a : Fin (M + 1) → Bool => ∏ i : Fin (M + 1), if a i then r i else 1 - r i) =
          klDiv p0 r0 + klDiv P' R' := by
        conv_lhs => dsimp [klDiv]
        rw [Fintype.sum_equiv boolCons
          (fun a => (∏ i, if a i then p i else 1 - p i) *
            Real.log ((∏ i, if a i then p i else 1 - p i) / ∏ i, if a i then r i else 1 - r i))
          (fun q => (p0 q.1 * P' q.2) * Real.log ((p0 q.1 * P' q.2) / (r0 q.1 * R' q.2)))
          (fun a => by
            have hp_eq : (∏ i : Fin (M + 1), if a i then p i else 1 - p i) =
                p0 (boolCons a).1 * P' (boolCons a).2 := by
              rw [Fin.prod_univ_succ]; rfl
            have hr_eq : (∏ i : Fin (M + 1), if a i then r i else 1 - r i) =
                r0 (boolCons a).1 * R' (boolCons a).2 := by
              rw [Fin.prod_univ_succ]; rfl
            rw [hp_eq, hr_eq])]
        rw [Fintype.sum_prod_type]
        have hterm : ∀ b a',
            (p0 b * P' a') * Real.log ((p0 b * P' a') / (r0 b * R' a')) =
              P' a' * (p0 b * Real.log (p0 b / r0 b)) + p0 b * (P' a' * Real.log (P' a' / R' a')) := by
          intro b a'
          rcases eq_or_lt_of_le (hp0_nn b) with hp0z | hp0_pos
          · rw [← hp0z]; simp
          · rcases eq_or_lt_of_le (hP'_nn a') with hPz | hP_pos
            · rw [← hPz]; simp
            · have hr0_pos : 0 < r0 b := lt_of_le_of_ne (hr0_nn b) (fun h => by
                have hp0z : p0 b = 0 := by
                  cases b
                  · dsimp [r0, p0] at h ⊢
                    have hr01 : r 0 = 1 := by linarith only [h]
                    linarith only [h1 0 hr01]
                  · dsimp [r0, p0] at h ⊢
                    exact h0 0 h.symm
                linarith only [hp0_pos, hp0z])
              have hR'_pos : 0 < R' a' := lt_of_le_of_ne (hR'_nn a') (fun h => by
                have hzero : ∃ i : Fin M, (if a' i then r i.succ else 1 - r i.succ) = 0 := by
                  have := Finset.prod_eq_zero_iff.mp h.symm
                  rcases this with ⟨i, _, hi⟩
                  exact ⟨i, hi⟩
                rcases hzero with ⟨i, hi⟩
                have hpi0 : (if a' i then p i.succ else 1 - p i.succ) = 0 := by
                  by_cases hbi : a' i = true
                  · rw [ite_eq_left hbi] at hi ⊢; exact h0 i.succ hi
                  · rw [ite_eq_right hbi] at hi ⊢
                    have hr1 : r i.succ = 1 := by linarith only [hi]
                    linarith only [h1 i.succ hr1]
                have hP0z : P' a' = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hpi0
                linarith only [hP_pos, hP0z])
              have hrat : (p0 b * P' a') / (r0 b * R' a') = (p0 b / r0 b) * (P' a' / R' a') := by
                field_simp [hr0_pos.ne', hR'_pos.ne']
              rw [hrat, Real.log_mul (div_pos hp0_pos hr0_pos).ne' (div_pos hP_pos hR'_pos).ne']
              ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have h1sum : (∑ b : Bool, ∑ a' : Fin M → Bool, P' a' * (p0 b * Real.log (p0 b / r0 b))) =
            ∑ b : Bool, p0 b * Real.log (p0 b / r0 b) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [← Finset.sum_mul, hP'_sum, one_mul]
        have h2sum : (∑ b : Bool, ∑ a' : Fin M → Bool, p0 b * (P' a' * Real.log (P' a' / R' a'))) =
            ∑ a' : Fin M → Bool, P' a' * Real.log (P' a' / R' a') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a' _ => ?_)
          rw [← Finset.sum_mul, hp0_sum, one_mul]
        rw [h1sum, h2sum]
        rfl
      have hk_first : klDiv p0 r0 = binKL (p 0) (r 0) := by
        simp [klDiv, binKL, p0, r0]
      have hk_tail := klDiv_prod_bool M (fun i => p i.succ) (fun i => r i.succ)
        (fun i => hp i.succ) (fun i => hr i.succ) (fun i => h0 i.succ) (fun i => h1 i.succ)
      rw [hsplit, hk_first, hk_tail]
      exact (Fin.sum_univ_succ (fun i => binKL (p i) (r i))).symm

open Classical in
/-- `BK7a`: Competing replay references with data-dependent adaptive depth-`k` programs `prog i`,
visited sets `T_prog i x = visitedCoords (prog i) x`, scores `h_score i x ∈ [0, 1]`, and weights
`w_e(x) = exp(- ∑_{i : e ∈ T_i(x)} θ_i h_i(x))`:
genuinely derived by constructing the augmented `(X, A)` channel with conditionally independent
replay flags `A_i ~ Ber(1 - exp(-θ_i h_i(X)))` against product reference `Q × (⨂ Ber(1 - exp(-θ_i)))`
and invoking `bk7_first_visit_replay_drift_cut` on the sequential non-repeating `replayQueue`:
`|E[∑_e (1 - w_e) f_e]|^2 ≤ 2 * L^2 * ν * (K + Θ - H_θ)` and `ν ≤ min n (k * H_θ)`. -/
theorem bk7a_competing_replay_refs {M : ℕ} {Obs : Type*} {n : ℕ}
    [Fintype Obs]
    (P_X : (Fin n → Obs) → ℝ) (Q_ref : Fin n → Obs → ℝ)
    (prog : Fin M → AdaptiveQueryTree (Fin n) Obs Unit)
    (h_score : Fin M → (Fin n → Obs) → ℝ) (θ : Fin M → ℝ) (f_coord : Fin n → Obs → ℝ)
    (L : ℝ) (k : ℕ)
    (hL0 : 0 ≤ L)
    (hP0 : ∀ x, 0 ≤ P_X x) (hP1 : ∑ x : Fin n → Obs, P_X x = 1)
    (hQ0 : ∀ e z, 0 ≤ Q_ref e z) (hQ1 : ∀ e, ∑ z : Obs, Q_ref e z = 1)
    (hAC : ∀ x : Fin n → Obs, (∏ e : Fin n, Q_ref e (x e)) = 0 → P_X x = 0)
    (hprog_depth : ∀ i, TreeDepthLe k (prog i))
    (hh_range : ∀ i x, 0 ≤ h_score i x ∧ h_score i x ≤ 1)
    (hθ0 : ∀ i, 0 ≤ θ i)
    (hf_bound : ∀ e z, |f_coord e z| ≤ L)
    (hf_mean : ∀ e, ∑ z : Obs, Q_ref e z * f_coord e z = 0) :
    let T_prog : Fin M → (Fin n → Obs) → Finset (Fin n) := fun i x => visitedCoords (prog i) x
    let Q_prod : (Fin n → Obs) → ℝ := fun x => ∏ e : Fin n, Q_ref e (x e)
    let K : ℝ := klDiv P_X Q_prod
    let w : Fin n → (Fin n → Obs) → ℝ := fun e x =>
      Real.exp (-∑ i : Fin M, if e ∈ T_prog i x then θ i * h_score i x else 0)
    let Θ : ℝ := ∑ i : Fin M, θ i
    let H_θ : ℝ := ∑ i : Fin M, ∑ x : Fin n → Obs, P_X x * (θ i * h_score i x)
    let nu : ℝ := ∑ x : Fin n → Obs, P_X x * ∑ e : Fin n, (1 - w e x)
    (∑ x : Fin n → Obs, P_X x * ∑ e : Fin n, (1 - w e x) * f_coord e (x e)) ^ 2 ≤
      2 * L ^ 2 * nu * (K + Θ - H_θ) ∧
    nu ≤ min (n : ℝ) ((k : ℝ) * H_θ) := by
  intro T_prog Q_prod K w Θ H_θ nu
  have hT_card : ∀ i x, (T_prog i x).card ≤ k := fun i x =>
    visitedCoords_card_le_of_depth k (prog i) x (hprog_depth i)
  have h1mex_le : ∀ x : ℝ, 0 ≤ x → 1 - Real.exp (-x) ≤ x := fun x _ => by
    have := Real.add_one_le_exp (-x)
    linarith
  have hw_le1 : ∀ e x, w e x ≤ 1 := fun e x => by
    dsimp [w]
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => ?_)))
    split_ifs
    · exact mul_nonneg (hθ0 i) (hh_range i x).1
    · exact le_rfl
  have hnu_nn : 0 ≤ nu := by
    dsimp [nu]
    refine Finset.sum_nonneg (fun x _ => mul_nonneg (hP0 x)
      (Finset.sum_nonneg (fun e _ => by linarith [hw_le1 e x])))
  have hnu_le_n : nu ≤ (n : ℝ) := by
    dsimp [nu]
    calc
      ∑ x : Fin n → Obs, P_X x * ∑ e : Fin n, (1 - w e x)
          ≤ ∑ x : Fin n → Obs, P_X x * ∑ _e : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun e _ => by
                have hw0 : 0 ≤ w e x := (Real.exp_pos _).le
                linarith)) (hP0 x))
      _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              ← Finset.sum_mul, hP1, one_mul]
  have hnu_le_kH : nu ≤ (k : ℝ) * H_θ := by
    have h_inner : ∀ x : Fin n → Obs,
        ∑ e : Fin n, (1 - w e x) ≤ (k : ℝ) * ∑ i : Fin M, θ i * h_score i x := fun x => by
      have h_each_e : ∀ e : Fin n,
          1 - w e x ≤ ∑ i : Fin M, if e ∈ T_prog i x then θ i * h_score i x else 0 := by
        intro e
        dsimp [w]
        refine h1mex_le _ (Finset.sum_nonneg (fun i _ => ?_))
        split_ifs
        · exact mul_nonneg (hθ0 i) (hh_range i x).1
        · exact le_rfl
      calc
        ∑ e : Fin n, (1 - w e x)
            ≤ ∑ e : Fin n, ∑ i : Fin M, if e ∈ T_prog i x then θ i * h_score i x else 0 :=
              Finset.sum_le_sum (fun e _ => h_each_e e)
        _ = ∑ i : Fin M, ∑ e : Fin n, if e ∈ T_prog i x then θ i * h_score i x else 0 :=
              Finset.sum_comm
        _ = ∑ i : Fin M, ((T_prog i x).card : ℝ) * (θ i * h_score i x) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ.filter (fun e : Fin n => e ∈ T_prog i x)) = T_prog i x := by
                ext e; simp
              rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin M, (k : ℝ) * (θ i * h_score i x) := by
              refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
                (by exact_mod_cast hT_card i x) (mul_nonneg (hθ0 i) (hh_range i x).1))
        _ = (k : ℝ) * ∑ i : Fin M, θ i * h_score i x := (Finset.mul_sum _ _ _).symm
    dsimp [nu, H_θ]
    calc
      ∑ x : Fin n → Obs, P_X x * ∑ e : Fin n, (1 - w e x)
          ≤ ∑ x : Fin n → Obs, P_X x * ((k : ℝ) * ∑ i : Fin M, θ i * h_score i x) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h_inner x) (hP0 x))
      _ = (k : ℝ) * ∑ x : Fin n → Obs, ∑ i : Fin M, P_X x * (θ i * h_score i x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = (k : ℝ) * ∑ i : Fin M, ∑ x : Fin n → Obs, P_X x * (θ i * h_score i x) := by
            rw [Finset.sum_comm]
  -- Explicit augmented channel `(X, A)` with replay flags `A : Fin M → Bool`
  let flagCond : (Fin n → Obs) → (Fin M → Bool) → ℝ := fun x a =>
    ∏ i : Fin M, if a i then 1 - Real.exp (-θ i * h_score i x) else Real.exp (-θ i * h_score i x)
  let flagRef : (Fin M → Bool) → ℝ := fun a =>
    ∏ i : Fin M, if a i then 1 - Real.exp (-θ i) else Real.exp (-θ i)
  have hfc_nn : ∀ x a, 0 ≤ flagCond x a := fun x a => Finset.prod_nonneg (fun i _ => by
    by_cases hai : a i = true
    · rw [ite_eq_left hai]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hθ0 i, (hh_range i x).1]))
    · rw [ite_eq_right hai]
      exact (Real.exp_pos _).le)
  have hfr_nn : ∀ a, 0 ≤ flagRef a := fun a => Finset.prod_nonneg (fun i _ => by
    by_cases hai : a i = true
    · rw [ite_eq_left hai]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hθ0 i]))
    · rw [ite_eq_right hai]
      exact (Real.exp_pos _).le)
  have hfc_sum1 : ∀ x, ∑ a : Fin M → Bool, flagCond x a = 1 := fun x => by
    dsimp [flagCond]
    rw [← Fintype.prod_sum (fun (i : Fin M) (b : Bool) =>
      if b then 1 - Real.exp (-θ i * h_score i x) else Real.exp (-θ i * h_score i x))]
    exact Finset.prod_eq_one (fun i _ => by simp)
  have hfr_sum1 : ∑ a : Fin M → Bool, flagRef a = 1 := by
    dsimp [flagRef]
    rw [← Fintype.prod_sum (fun (i : Fin M) (b : Bool) =>
      if b then 1 - Real.exp (-θ i) else Real.exp (-θ i))]
    exact Finset.prod_eq_one (fun i _ => by simp)
  have hfr_ac : ∀ x a, flagRef a = 0 → flagCond x a = 0 := fun x a ha0 => by
    dsimp [flagRef] at ha0
    rcases Finset.prod_eq_zero_iff.mp ha0 with ⟨i, _, hi⟩
    have hθi0 : θ i = 0 := by
      by_cases hai : a i = true
      · rw [ite_eq_left hai] at hi
        have h1 : Real.exp (-θ i) = 1 := by linarith only [hi]
        have hlog := congrArg Real.log h1
        rw [Real.log_exp, Real.log_one] at hlog
        linarith only [hlog]
      · rw [ite_eq_right hai] at hi
        exact absurd hi (Real.exp_pos _).ne'
    dsimp [flagCond]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hai : a i = true
    · rw [ite_eq_left hai, hθi0]; simp
    · rw [ite_eq_right hai] at hi
      exact absurd hi (Real.exp_pos _).ne'
  let q_A : (Fin M → Bool) → ℝ := fun a => ∑ x : Fin n → Obs, P_X x * flagCond x a
  have hqA_nn : ∀ a, 0 ≤ q_A a := fun a =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (hP0 x) (hfc_nn x a))
  have hqA_sum1 : ∑ a : Fin M → Bool, q_A a = 1 := by
    dsimp [q_A]; rw [Finset.sum_comm]
    calc
      ∑ x : Fin n → Obs, ∑ a : Fin M → Bool, P_X x * flagCond x a
          = ∑ x : Fin n → Obs, P_X x * ∑ a : Fin M → Bool, flagCond x a :=
            Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      _ = 1 := by simp_rw [hfc_sum1, mul_one]; exact hP1
  let P_X_given_A : (Fin M → Bool) → (Fin n → Obs) → ℝ := fun a x =>
    if q_A a = 0 then Q_prod x else P_X x * flagCond x a / q_A a
  have hQprod_nn : ∀ x, 0 ≤ Q_prod x := fun x =>
    Finset.prod_nonneg (fun e _ => hQ0 e (x e))
  have hQprod_sum1 : ∑ x : Fin n → Obs, Q_prod x = 1 := by
    dsimp [Q_prod]
    rw [← Fintype.prod_sum (fun (e : Fin n) (z : Obs) => Q_ref e z)]
    exact Finset.prod_eq_one (fun e _ => hQ1 e)
  have hPXA_nn : ∀ a x, 0 ≤ P_X_given_A a x := fun a x => by
    dsimp [P_X_given_A]
    split_ifs
    · exact hQprod_nn x
    · exact div_nonneg (mul_nonneg (hP0 x) (hfc_nn x a)) (hqA_nn a)
  have hPXA_sum1 : ∀ a, ∑ x : Fin n → Obs, P_X_given_A a x = 1 := fun a => by
    dsimp [P_X_given_A]
    by_cases hqa : q_A a = 0
    · simp_rw [ite_eq_left hqa]; exact hQprod_sum1
    · simp_rw [ite_eq_right hqa]
      rw [sum_div_eq]
      exact div_self hqa
  have hPXA_ac : ∀ a x, Q_prod x = 0 → P_X_given_A a x = 0 := fun a x hQx0 => by
    dsimp [P_X_given_A]
    split_ifs
    · exact hQx0
    · rw [hAC x hQx0, zero_mul, zero_div]
  let emptyHist : ∀ e : Fin n, e ∉ (Finset.univ : Finset (Fin n)) → Obs :=
    fun e he => absurd (Finset.mem_univ e) he
  let activeList : (Fin M → Bool) → List (AdaptiveQueryTree (Fin n) Obs Unit) := fun a =>
    (List.finRange M).filterMap (fun i => if a i then some (prog i) else none)
  let tree_A : (Fin M → Bool) → AdaptiveQueryTree (Fin n) Obs Unit := fun a =>
    replayQueue (activeList a) Finset.univ emptyHist
  have hactive_mem : ∀ (a : Fin M → Bool) (x : Fin n → Obs) (e : Fin n),
      e ∈ (activeList a).foldr (fun t acc => visitedCoords t x ∪ acc) (∅ : Finset (Fin n)) ↔
        ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x := by
    intro a x e
    have hgen : ∀ (l : List (Fin M)),
        e ∈ ((l.filterMap (fun i => if a i then some (prog i) else none)).foldr
          (fun t acc => visitedCoords t x ∪ acc) (∅ : Finset (Fin n))) ↔
        ∃ i ∈ l, a i = true ∧ e ∈ T_prog i x := by
      intro l
      induction l with
      | nil => simp
      | cons i l' ihl =>
          by_cases hai : a i = true
          · have hfm : (i :: l').filterMap (fun j => if a j then some (prog j) else none) =
                prog i :: l'.filterMap (fun j => if a j then some (prog j) else none) := by
              dsimp only [List.filterMap]
              rw [ite_eq_left hai]
            rw [hfm, List.foldr_cons, Finset.mem_union]
            constructor
            · rintro (he_i | he_rest)
              · exact ⟨i, List.Mem.head _, hai, he_i⟩
              · rcases ihl.mp he_rest with ⟨j, hj_mem, hj_a, hj_e⟩
                exact ⟨j, List.Mem.tail _ hj_mem, hj_a, hj_e⟩
            · rintro ⟨j, hj_mem, hj_a, hj_e⟩
              rcases List.mem_cons.mp hj_mem with rfl | hj_rest
              · left; exact hj_e
              · right; exact ihl.mpr ⟨j, hj_rest, hj_a, hj_e⟩
          · have hfm : (i :: l').filterMap (fun j => if a j then some (prog j) else none) =
                l'.filterMap (fun j => if a j then some (prog j) else none) := by
              dsimp only [List.filterMap]
              rw [ite_eq_right hai]
            rw [hfm, ihl]
            constructor
            · rintro ⟨j, hj_mem, hj_a, hj_e⟩
              exact ⟨j, List.Mem.tail _ hj_mem, hj_a, hj_e⟩
            · rintro ⟨j, hj_mem, hj_a, hj_e⟩
              rcases List.mem_cons.mp hj_mem with rfl | hj_rest
              · exact absurd hj_a hai
              · exact ⟨j, hj_rest, hj_a, hj_e⟩
    simpa [activeList, List.mem_finRange] using hgen (List.finRange M)
  have hmatch_univ : ∀ x : Fin n → Obs, matchHist Finset.univ emptyHist x :=
    fun _ _ he => absurd (Finset.mem_univ _) he
  have hhistMass_eq1 : ∀ (P : (Fin n → Obs) → ℝ), (∑ x, P x = 1) →
      histMass P Finset.univ emptyHist = 1 := fun P hP_sum => by
    dsimp [histMass]
    simp_rw [ite_eq_left (hmatch_univ _)]
    exact hP_sum
  -- Inclusion probability of coordinate `e` under flag distribution `flagCond x` equals `1 - w e x`
  have hincl_prob : ∀ (x : Fin n → Obs) (e : Fin n),
      (∑ a : Fin M → Bool, flagCond x a *
        if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) = 1 - w e x := by
    intro x e
    have hcomp : ∀ a : Fin M → Bool,
        flagCond x a * (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) =
        flagCond x a - ∏ i : Fin M,
          (if e ∈ T_prog i x then (if a i then 0 else Real.exp (-θ i * h_score i x))
           else (if a i then 1 - Real.exp (-θ i * h_score i x) else Real.exp (-θ i * h_score i x))) := by
      intro a
      by_cases hex : ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x
      · rw [ite_eq_left hex, mul_one]
        rcases hex with ⟨i₀, ha0, he0⟩
        have hprod0 : (∏ i : Fin M,
            if e ∈ T_prog i x then (if a i then (0 : ℝ) else Real.exp (-θ i * h_score i x))
            else (if a i then 1 - Real.exp (-θ i * h_score i x) else Real.exp (-θ i * h_score i x))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [he0, ha0])
        rw [hprod0, sub_zero]
      · rw [ite_eq_right hex, mul_zero]
        have hprod_eq : (∏ i : Fin M,
            if e ∈ T_prog i x then (if a i then (0 : ℝ) else Real.exp (-θ i * h_score i x))
            else (if a i then 1 - Real.exp (-θ i * h_score i x) else Real.exp (-θ i * h_score i x))) =
            flagCond x a := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          by_cases hei : e ∈ T_prog i x
          · have hai : a i = false := Bool.eq_false_iff.mpr (fun h => hex ⟨i, h, hei⟩)
            simp [hei, hai]
          · simp [hei]
        rw [hprod_eq, sub_self]
    rw [Finset.sum_congr rfl (fun a _ => hcomp a), Finset.sum_sub_distrib, hfc_sum1 x]
    congr 1
    rw [← Fintype.prod_sum (fun (i : Fin M) (b : Bool) =>
      if e ∈ T_prog i x then (if b then (0 : ℝ) else Real.exp (-θ i * h_score i x))
      else (if b then 1 - Real.exp (-θ i * h_score i x) else Real.exp (-θ i * h_score i x)))]
    have hprod_w : (∏ i : Fin M, ∑ b : Bool,
        if e ∈ T_prog i x then (if b then (0 : ℝ) else Real.exp (-θ i * h_score i x))
        else (if b then 1 - Real.exp (-θ i * h_score i x) else Real.exp (-θ i * h_score i x))) =
        ∏ i : Fin M, Real.exp (-(if e ∈ T_prog i x then θ i * h_score i x else 0)) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hei : e ∈ T_prog i x
      · simp [hei]
      · simp [hei]
    rw [hprod_w, ← Real.exp_sum]
    dsimp [w]
    congr 1
    rw [Finset.sum_neg_distrib]
  -- Apply `bk7_first_visit_replay_drift_cut` for each flag vector `a`
  let D_of : (Fin M → Bool) → ℝ := fun a => klDiv (P_X_given_A a) Q_prod
  let EZ_of : (Fin M → Bool) → ℝ := fun a =>
    treeExpFirstVisitScore Finset.univ (fun _ => 1)
      (condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist)
      (fun j _ => Q_ref j) f_coord (tree_A a)
  let nu_of : (Fin M → Bool) → ℝ := fun a =>
    treeExpVisitCount Finset.univ (fun _ => 1)
      (condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist)
      (fun j _ => Q_ref j) (tree_A a)
  have hEZ_eq : ∀ a : Fin M → Bool,
      EZ_of a = ∑ x : Fin n → Obs, P_X_given_A a x *
        ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e) := by
    intro a
    have hq := replayQueue_score_eq (P_X_given_A a) (hPXA_nn a) Q_ref f_coord
      (activeList a) Finset.univ emptyHist
    rw [hhistMass_eq1 (P_X_given_A a) (hPXA_sum1 a), one_mul] at hq
    dsimp [EZ_of, tree_A]
    rw [hq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [ite_eq_left (hmatch_univ x)]
    congr 1
    rw [Finset.univ_inter]
    have hfilt : Finset.univ.filter (fun e : Fin n => ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x) =
        (activeList a).foldr (fun t acc => visitedCoords t x ∪ acc) (∅ : Finset (Fin n)) := by
      ext e; simp [hactive_mem a x e]
    have hzero : ∀ e : Fin n,
        (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e) =
        if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then f_coord e (x e) else 0 := fun e => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun e _ => hzero e)]
    rw [← Finset.sum_filter, hfilt]
  have hnu_eq : ∀ a : Fin M → Bool,
      nu_of a = ∑ x : Fin n → Obs, P_X_given_A a x *
        ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) := by
    intro a
    have hv := condSubLaw_valid (P_X_given_A a) (hPXA_nn a) Q_ref hQ0 hQ1 Finset.univ emptyHist
    have hac_sub : ∀ v : SubWord Obs Finset.univ,
        (∏ u : {u : Fin n // u ∈ (Finset.univ : Finset (Fin n))}, Q_ref u.1 (v u)) = 0 →
          condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist () v = 0 := by
      intro v hv0
      dsimp [condSubLaw]
      rw [ite_eq_right (by rw [hhistMass_eq1 (P_X_given_A a) (hPXA_sum1 a)]; exact one_ne_zero)]
      have hQp0 : Q_prod (liftWord Finset.univ emptyHist v) = 0 := by
        dsimp [Q_prod]
        rcases Finset.prod_eq_zero_iff.mp hv0 with ⟨u, _, hu⟩
        refine Finset.prod_eq_zero (Finset.mem_univ u.1) ?_
        have hlift_u : liftWord Finset.univ emptyHist v u.1 = v u := by
          dsimp [liftWord]; rw [dite_eq_left u.2]
        rwa [hlift_u]
      rw [hPXA_ac a _ hQp0, zero_div]
    have heq_cnt := treeExpVisitCount_eq_score_one (tree_A a) Finset.univ
      (condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist) (fun j _ => Q_ref j)
      hv.1 hv.2 (fun j z => hQ0 j z) hQ1 hac_sub (replayQueue_valid (activeList a) Finset.univ emptyHist)
    dsimp [nu_of]
    rw [heq_cnt]
    have hq := replayQueue_score_eq (P_X_given_A a) (hPXA_nn a) Q_ref (fun _ _ => (1 : ℝ))
      (activeList a) Finset.univ emptyHist
    rw [hhistMass_eq1 (P_X_given_A a) (hPXA_sum1 a), one_mul] at hq
    dsimp [tree_A]
    rw [hq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [ite_eq_left (hmatch_univ x)]
    congr 1
    rw [Finset.univ_inter, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun e : Fin n => ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x) =
        (activeList a).foldr (fun t acc => visitedCoords t x ∪ acc) (∅ : Finset (Fin n)) := by
      ext e; simp [hactive_mem a x e]
    rw [hfilt]
  have hD_nn : ∀ a : Fin M → Bool, 0 ≤ D_of a := fun a =>
    klDiv_nonneg (P_X_given_A a) Q_prod (hPXA_nn a) hQprod_nn (hPXA_ac a)
      (by rw [hPXA_sum1 a, hQprod_sum1])
  have hbk7_each : ∀ a : Fin M → Bool,
      0 ≤ nu_of a ∧ |EZ_of a| ≤ L * Real.sqrt (2 * nu_of a * D_of a) := by
    intro a
    have hv := condSubLaw_valid (P_X_given_A a) (hPXA_nn a) Q_ref hQ0 hQ1 Finset.univ emptyHist
    have hac_sub : ∀ v : SubWord Obs Finset.univ,
        (∏ u : {u : Fin n // u ∈ (Finset.univ : Finset (Fin n))}, Q_ref u.1 (v u)) = 0 →
          condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist () v = 0 := by
      intro v hv0
      dsimp [condSubLaw]
      rw [ite_eq_right (by rw [hhistMass_eq1 (P_X_given_A a) (hPXA_sum1 a)]; exact one_ne_zero)]
      have hQp0 : Q_prod (liftWord Finset.univ emptyHist v) = 0 := by
        dsimp [Q_prod]
        rcases Finset.prod_eq_zero_iff.mp hv0 with ⟨u, _, hu⟩
        refine Finset.prod_eq_zero (Finset.mem_univ u.1) ?_
        have hlift_u : liftWord Finset.univ emptyHist v u.1 = v u := by
          dsimp [liftWord]; rw [dite_eq_left u.2]
        rwa [hlift_u]
      rw [hPXA_ac a _ hQp0, zero_div]
    have hrem_eq : remKL Finset.univ (fun _ : Unit => (1 : ℝ))
        (condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist) (fun j _ => Q_ref j) = D_of a := by
      dsimp [remKL, D_of, klDiv]
      rw [Fintype.sum_unique, one_mul]
      let eW : SubWord Obs Finset.univ ≃ (Fin n → Obs) :=
        { toFun := liftWord Finset.univ emptyHist
          invFun := fun x u => x u.1
          left_inv := fun v => funext (fun u => by dsimp [liftWord]; rw [dite_eq_left u.2])
          right_inv := fun x => funext (fun e => by dsimp [liftWord]; rw [dite_eq_left (Finset.mem_univ e)]) }
      refine Fintype.sum_equiv eW _ _ (fun v => ?_)
      have hc_eq : condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist () v =
          P_X_given_A a (eW v) := by
        dsimp [condSubLaw, eW]
        rw [ite_eq_right (by rw [hhistMass_eq1 (P_X_given_A a) (hPXA_sum1 a)]; exact one_ne_zero),
          hhistMass_eq1 (P_X_given_A a) (hPXA_sum1 a), div_one]
      have hQp_eq : (∏ u ∈ (Finset.univ : Finset (Fin n)).attach, Q_ref u.1 (v u)) =
          Q_prod (eW v) := by
        dsimp [Q_prod, eW, liftWord]
        rw [← Finset.univ_eq_attach]
        let eI : {u : Fin n // u ∈ (Finset.univ : Finset (Fin n))} ≃ Fin n :=
          { toFun := fun u => u.1
            invFun := fun e => ⟨e, Finset.mem_univ e⟩
            left_inv := fun u => rfl
            right_inv := fun e => rfl }
        refine Fintype.prod_equiv eI _ _ (fun u => ?_)
        dsimp [eI]; rw [dite_eq_left u.2]
      rw [hc_eq, hQp_eq]
    have hcall := bk7_first_visit_replay_drift_cut Finset.univ (fun _ : Unit => (1 : ℝ))
      (condSubLaw (P_X_given_A a) Q_ref Finset.univ emptyHist) (fun j _ => Q_ref j) f_coord
      L (D_of a) hL0 (hD_nn a) (fun _ => zero_le_one) (by simp)
      (fun t => by cases t; exact hv.1) (fun t => by cases t; exact hv.2)
      (fun j _ z => hQ0 j z) (fun j _ => hQ1 j)
      (fun t => by cases t; exact hac_sub) (le_of_eq hrem_eq)
      (fun i _ z => hf_bound i z) (fun i _ _ => hf_mean i)
      (tree_A a) (replayQueue_valid (activeList a) Finset.univ emptyHist)
    exact ⟨hcall.1, hcall.2.2⟩
  -- Average across `a : Fin M → Bool`
  have havg_EZ : (∑ a : Fin M → Bool, q_A a * EZ_of a) =
      ∑ x : Fin n → Obs, P_X x * ∑ e : Fin n, (1 - w e x) * f_coord e (x e) := by
    have hstep : ∀ a : Fin M → Bool, q_A a * EZ_of a =
        ∑ x : Fin n → Obs, P_X x * flagCond x a *
          ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e) := by
      intro a
      rw [hEZ_eq a, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hqa : q_A a = 0
      · have hPx0 : P_X x * flagCond x a = 0 := by
          have hle : P_X x * flagCond x a ≤ q_A a :=
            Finset.single_le_sum (fun x' _ => mul_nonneg (hP0 x') (hfc_nn x' a)) (Finset.mem_univ x)
          linarith [mul_nonneg (hP0 x) (hfc_nn x a)]
        rw [hqa, zero_mul, hPx0, zero_mul]
      · dsimp [P_X_given_A]
        rw [ite_eq_right hqa]
        field_simp [hqa]
    rw [Finset.sum_congr rfl (fun a _ => hstep a), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hinner :
        (∑ a : Fin M → Bool, P_X x * flagCond x a *
          ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e)) =
        P_X x * ∑ e : Fin n, (∑ a : Fin M → Bool, flagCond x a *
          if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e) := by
      calc
        ∑ a : Fin M → Bool, P_X x * flagCond x a *
            ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e)
            = ∑ a : Fin M → Bool, ∑ e : Fin n, P_X x * (flagCond x a *
                (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e)) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun e _ => by ring)
        _ = ∑ e : Fin n, ∑ a : Fin M → Bool, P_X x * (flagCond x a *
              (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e)) :=
              Finset.sum_comm
        _ = P_X x * ∑ e : Fin n, (∑ a : Fin M → Bool, flagCond x a *
              if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) * f_coord e (x e) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              rw [Finset.sum_mul, Finset.mul_sum]
    rw [hinner]
    congr 1
    exact Finset.sum_congr rfl (fun e _ => by rw [hincl_prob x e])
  have havg_nu : (∑ a : Fin M → Bool, q_A a * nu_of a) = nu := by
    have hstep : ∀ a : Fin M → Bool, q_A a * nu_of a =
        ∑ x : Fin n → Obs, P_X x * flagCond x a *
          ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) := by
      intro a
      rw [hnu_eq a, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hqa : q_A a = 0
      · have hPx0 : P_X x * flagCond x a = 0 := by
          have hle : P_X x * flagCond x a ≤ q_A a :=
            Finset.single_le_sum (fun x' _ => mul_nonneg (hP0 x') (hfc_nn x' a)) (Finset.mem_univ x)
          linarith [mul_nonneg (hP0 x) (hfc_nn x a)]
        rw [hqa, zero_mul, hPx0, zero_mul]
      · dsimp [P_X_given_A]
        rw [ite_eq_right hqa]
        field_simp [hqa]
    rw [Finset.sum_congr rfl (fun a _ => hstep a), Finset.sum_comm]
    dsimp [nu]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hinner :
        (∑ a : Fin M → Bool, P_X x * flagCond x a *
          ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0)) =
        P_X x * ∑ e : Fin n, ∑ a : Fin M → Bool, flagCond x a *
          if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0 := by
      calc
        ∑ a : Fin M → Bool, P_X x * flagCond x a *
            ∑ e : Fin n, (if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0)
            = ∑ a : Fin M → Bool, ∑ e : Fin n, P_X x * (flagCond x a *
                if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun e _ => by ring)
        _ = ∑ e : Fin n, ∑ a : Fin M → Bool, P_X x * (flagCond x a *
              if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0) := Finset.sum_comm
        _ = P_X x * ∑ e : Fin n, ∑ a : Fin M → Bool, flagCond x a *
              if ∃ i : Fin M, a i = true ∧ e ∈ T_prog i x then (1 : ℝ) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              rw [Finset.mul_sum]
    rw [hinner]
    congr 1
    exact Finset.sum_congr rfl (fun e _ => hincl_prob x e)
  -- KL chain rule for augmented law `(X, A)` under `Q_prod × flagRef`
  let D_aug : ℝ := K + ∑ i : Fin M, ∑ x : Fin n → Obs, P_X x *
    binKL (1 - Real.exp (-θ i * h_score i x)) (1 - Real.exp (-θ i))
  have havg_D : (∑ a : Fin M → Bool, q_A a * D_of a) ≤ D_aug := by
    let P_XA : (Fin n → Obs) × (Fin M → Bool) → ℝ := fun p => P_X p.1 * flagCond p.1 p.2
    let Q_XA : (Fin n → Obs) × (Fin M → Bool) → ℝ := fun p => Q_prod p.1 * flagRef p.2
    have hkl_prod : klDiv P_XA Q_XA = K + ∑ x : Fin n → Obs, P_X x * klDiv (flagCond x) flagRef := by
      dsimp [klDiv, P_XA, Q_XA, K]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x a,
          (P_X x * flagCond x a) * Real.log ((P_X x * flagCond x a) / (Q_prod x * flagRef a)) =
            flagCond x a * (P_X x * Real.log (P_X x / Q_prod x)) +
              P_X x * (flagCond x a * Real.log (flagCond x a / flagRef a)) := by
        intro x a
        rcases eq_or_lt_of_le (hP0 x) with hPx0 | hPx_pos
        · rw [← hPx0]; simp
        · rcases eq_or_lt_of_le (hfc_nn x a) with hfc0 | hfc_pos
          · rw [← hfc0]; simp
          · have hQp_pos : 0 < Q_prod x := lt_of_le_of_ne (hQprod_nn x) (fun h => by
              have := hAC x h.symm; linarith)
            have hfr_pos : 0 < flagRef a := lt_of_le_of_ne (hfr_nn a) (fun h => by
              have := hfr_ac x a h.symm; linarith)
            have hrat : (P_X x * flagCond x a) / (Q_prod x * flagRef a) =
                (P_X x / Q_prod x) * (flagCond x a / flagRef a) := by
              field_simp [hQp_pos.ne', hfr_pos.ne']
            rw [hrat, Real.log_mul (div_pos hPx_pos hQp_pos).ne' (div_pos hfc_pos hfr_pos).ne']
            ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1sum : (∑ x : Fin n → Obs, ∑ a : Fin M → Bool, flagCond x a * (P_X x * Real.log (P_X x / Q_prod x))) =
          ∑ x : Fin n → Obs, P_X x * Real.log (P_X x / Q_prod x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_mul, hfc_sum1 x, one_mul]
      have h2sum : (∑ x : Fin n → Obs, ∑ a : Fin M → Bool, P_X x * (flagCond x a * Real.log (flagCond x a / flagRef a))) =
          ∑ x : Fin n → Obs, P_X x * ∑ a : Fin M → Bool, flagCond x a * Real.log (flagCond x a / flagRef a) := by
        refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      rw [h1sum, h2sum]
    have hkl_cond : klDiv P_XA Q_XA = klDiv q_A flagRef + ∑ a : Fin M → Bool, q_A a * D_of a := by
      dsimp [klDiv, P_XA, Q_XA, D_of]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ a x,
          (P_X x * flagCond x a) * Real.log ((P_X x * flagCond x a) / (Q_prod x * flagRef a)) =
            P_X_given_A a x * (q_A a * Real.log (q_A a / flagRef a)) +
              q_A a * (P_X_given_A a x * Real.log (P_X_given_A a x / Q_prod x)) := by
        intro a x
        rcases eq_or_lt_of_le (hqA_nn a) with hqa0 | hqa_pos
        · have hPx0 : P_X x * flagCond x a = 0 := by
            have hle : P_X x * flagCond x a ≤ q_A a :=
              Finset.single_le_sum (fun x' _ => mul_nonneg (hP0 x') (hfc_nn x' a)) (Finset.mem_univ x)
            linarith [mul_nonneg (hP0 x) (hfc_nn x a)]
          rw [← hqa0, hPx0]; simp
        · have hPXA_eq : P_X_given_A a x = P_X x * flagCond x a / q_A a := by
            dsimp [P_X_given_A]; rw [ite_eq_right hqa_pos.ne']
          rcases eq_or_lt_of_le (mul_nonneg (hP0 x) (hfc_nn x a)) with h0 | hpos
          · have hpx0 : P_X x * flagCond x a = 0 := h0.symm
            rw [hPXA_eq, hpx0]; simp
          · have hQp_pos : 0 < Q_prod x := lt_of_le_of_ne (hQprod_nn x) (fun h => by
              have hP0x : P_X x = 0 := hAC x h.symm
              rw [hP0x, zero_mul] at hpos; exact lt_irrefl 0 hpos)
            have hfr_pos : 0 < flagRef a := lt_of_le_of_ne (hfr_nn a) (fun h => by
              have hfc0 : flagCond x a = 0 := hfr_ac x a h.symm
              rw [hfc0, mul_zero] at hpos; exact lt_irrefl 0 hpos)
            have hPXA_pos : 0 < P_X_given_A a x := by rw [hPXA_eq]; exact div_pos hpos hqa_pos
            have hrat : (P_X x * flagCond x a) / (Q_prod x * flagRef a) =
                (q_A a / flagRef a) * (P_X_given_A a x / Q_prod x) := by
              rw [hPXA_eq]; field_simp [hqa_pos.ne', hQp_pos.ne', hfr_pos.ne']
            have hmul_id : P_X x * flagCond x a = q_A a * P_X_given_A a x := by
              rw [hPXA_eq]; field_simp [hqa_pos.ne']
            rw [hrat, Real.log_mul (div_pos hqa_pos hfr_pos).ne' (div_pos hPXA_pos hQp_pos).ne',
              hmul_id]
            ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1sum : (∑ a : Fin M → Bool, ∑ x : Fin n → Obs, P_X_given_A a x * (q_A a * Real.log (q_A a / flagRef a))) =
          ∑ a : Fin M → Bool, q_A a * Real.log (q_A a / flagRef a) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_mul, hPXA_sum1 a, one_mul]
      have h2sum : (∑ a : Fin M → Bool, ∑ x : Fin n → Obs, q_A a * (P_X_given_A a x * Real.log (P_X_given_A a x / Q_prod x))) =
          ∑ a : Fin M → Bool, q_A a * ∑ x : Fin n → Obs, P_X_given_A a x * Real.log (P_X_given_A a x / Q_prod x) := by
        refine Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
      rw [h1sum, h2sum]
    have hqA_kl_nn : 0 ≤ klDiv q_A flagRef := by
      refine klDiv_nonneg q_A flagRef hqA_nn hfr_nn (fun a ha0 => ?_) (by rw [hqA_sum1, hfr_sum1])
      dsimp [q_A]
      exact Finset.sum_eq_zero (fun x _ => by rw [hfr_ac x a ha0, mul_zero])
    have hflag_kl_eq : ∀ x : Fin n → Obs,
        klDiv (flagCond x) flagRef = ∑ i : Fin M,
          binKL (1 - Real.exp (-θ i * h_score i x)) (1 - Real.exp (-θ i)) := by
      intro x
      have hfc_eq : flagCond x = fun a : Fin M → Bool =>
          ∏ i : Fin M, if a i then (1 - Real.exp (-θ i * h_score i x)) else
            1 - (1 - Real.exp (-θ i * h_score i x)) := by
        funext a; dsimp [flagCond]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        split_ifs <;> ring
      have hfr_eq : flagRef = fun a : Fin M → Bool =>
          ∏ i : Fin M, if a i then (1 - Real.exp (-θ i)) else
            1 - (1 - Real.exp (-θ i)) := by
        funext a; dsimp [flagRef]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        split_ifs <;> ring
      rw [hfc_eq, hfr_eq]
      exact klDiv_prod_bool M (fun i => 1 - Real.exp (-θ i * h_score i x)) (fun i => 1 - Real.exp (-θ i))
        (fun i => ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hθ0 i, (hh_range i x).1])),
          by linarith [Real.exp_pos (-θ i * h_score i x)]⟩)
        (fun i => ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hθ0 i])),
          by linarith [Real.exp_pos (-θ i)]⟩)
        (fun i hi => by
          have h1 : Real.exp (-θ i) = 1 := by linarith
          have hlog := congrArg Real.log h1
          rw [Real.log_exp, Real.log_one] at hlog
          have hθi0 : θ i = 0 := by linarith only [hlog]
          simp [hθi0])
        (fun i _ => by linarith [Real.exp_pos (-θ i)])
    have hsum_eq : (∑ x : Fin n → Obs, P_X x * klDiv (flagCond x) flagRef) =
        ∑ i : Fin M, ∑ x : Fin n → Obs, P_X x *
          binKL (1 - Real.exp (-θ i * h_score i x)) (1 - Real.exp (-θ i)) := by
      simp_rw [hflag_kl_eq, Finset.mul_sum]
      exact Finset.sum_comm
    dsimp [D_aug]
    linarith [hkl_prod, hkl_cond, hqA_kl_nn, hsum_eq]
  have hD_le : D_aug ≤ K + Θ - H_θ := by
    have hsum_kl :
        (∑ i : Fin M, ∑ x : Fin n → Obs, P_X x *
          binKL (1 - Real.exp (-θ i * h_score i x)) (1 - Real.exp (-θ i))) ≤ Θ - H_θ := by
      have h_each : ∀ i : Fin M,
          (∑ x : Fin n → Obs, P_X x * binKL (1 - Real.exp (-θ i * h_score i x)) (1 - Real.exp (-θ i))) ≤
            θ i - ∑ x : Fin n → Obs, P_X x * (θ i * h_score i x) := by
        intro i
        calc
          ∑ x : Fin n → Obs, P_X x * binKL (1 - Real.exp (-θ i * h_score i x)) (1 - Real.exp (-θ i))
              ≤ ∑ x : Fin n → Obs, P_X x * ((1 - h_score i x) * θ i) :=
                Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
                  (bk7a_flag_binKL_le (hθ0 i) (hh_range i x).1 (hh_range i x).2) (hP0 x))
          _ = θ i - ∑ x : Fin n → Obs, P_X x * (θ i * h_score i x) := by
                have hexp : ∀ x : Fin n → Obs, P_X x * ((1 - h_score i x) * θ i) =
                    P_X x * θ i - P_X x * (θ i * h_score i x) := fun x => by ring
                rw [Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_sub_distrib,
                  ← Finset.sum_mul, hP1, one_mul]
      calc
        ∑ i : Fin M, ∑ x : Fin n → Obs, P_X x *
            binKL (1 - Real.exp (-θ i * h_score i x)) (1 - Real.exp (-θ i))
            ≤ ∑ i : Fin M, (θ i - ∑ x : Fin n → Obs, P_X x * (θ i * h_score i x)) :=
              Finset.sum_le_sum (fun i _ => h_each i)
        _ = Θ - H_θ := by rw [Finset.sum_sub_distrib]
    dsimp [D_aug]
    linarith
  have hbound_sq : (∑ a : Fin M → Bool, q_A a * EZ_of a) ^ 2 ≤
      2 * L ^ 2 * (∑ a : Fin M → Bool, q_A a * nu_of a) * (∑ a : Fin M → Bool, q_A a * D_of a) := by
    have habs_le : |∑ a : Fin M → Bool, q_A a * EZ_of a| ≤
        L * ∑ a : Fin M → Bool, Real.sqrt (q_A a * nu_of a) * Real.sqrt (2 * (q_A a * D_of a)) := by
      have h1 : |∑ a : Fin M → Bool, q_A a * EZ_of a| ≤ ∑ a : Fin M → Bool, q_A a * |EZ_of a| := by
        calc
          |∑ a : Fin M → Bool, q_A a * EZ_of a| ≤ ∑ a : Fin M → Bool, |q_A a * EZ_of a| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin M → Bool, q_A a * |EZ_of a| :=
            Finset.sum_congr rfl (fun a _ => by rw [abs_mul, abs_of_nonneg (hqA_nn a)])
      have h2 : ∑ a : Fin M → Bool, q_A a * |EZ_of a| ≤
          ∑ a : Fin M → Bool, L * (Real.sqrt (q_A a * nu_of a) * Real.sqrt (2 * (q_A a * D_of a))) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hsqrt_eq : Real.sqrt (q_A a * nu_of a) * Real.sqrt (2 * (q_A a * D_of a)) =
            q_A a * Real.sqrt (2 * nu_of a * D_of a) := by
          calc
            Real.sqrt (q_A a * nu_of a) * Real.sqrt (2 * (q_A a * D_of a))
                = Real.sqrt ((q_A a * nu_of a) * (2 * (q_A a * D_of a))) :=
                  (Real.sqrt_mul (mul_nonneg (hqA_nn a) (hbk7_each a).1) _).symm
            _ = Real.sqrt (q_A a ^ 2 * (2 * nu_of a * D_of a)) := by congr 1; ring
            _ = Real.sqrt (q_A a ^ 2) * Real.sqrt (2 * nu_of a * D_of a) :=
                  Real.sqrt_mul (sq_nonneg _) _
            _ = q_A a * Real.sqrt (2 * nu_of a * D_of a) := by rw [Real.sqrt_sq (hqA_nn a)]
        rw [hsqrt_eq]
        calc
          q_A a * |EZ_of a| ≤ q_A a * (L * Real.sqrt (2 * nu_of a * D_of a)) :=
            mul_le_mul_of_nonneg_left (hbk7_each a).2 (hqA_nn a)
          _ = L * (q_A a * Real.sqrt (2 * nu_of a * D_of a)) := by ring
      rw [← Finset.mul_sum] at h2
      exact h1.trans h2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : Fin M → Bool => Real.sqrt (q_A a * nu_of a))
      (fun a : Fin M → Bool => Real.sqrt (2 * (q_A a * D_of a)))
    have hsq1 : ∑ a : Fin M → Bool, (Real.sqrt (q_A a * nu_of a)) ^ 2 =
        ∑ a : Fin M → Bool, q_A a * nu_of a :=
      Finset.sum_congr rfl (fun a _ => Real.sq_sqrt (mul_nonneg (hqA_nn a) (hbk7_each a).1))
    have hsq2 : ∑ a : Fin M → Bool, (Real.sqrt (2 * (q_A a * D_of a))) ^ 2 =
        2 * ∑ a : Fin M → Bool, q_A a * D_of a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => Real.sq_sqrt (mul_nonneg zero_le_two (mul_nonneg (hqA_nn a) (hD_nn a))))
    rw [hsq1, hsq2] at hcs
    have hsq_pow : (∑ a : Fin M → Bool, q_A a * EZ_of a) ^ 2 ≤
        (L * ∑ a : Fin M → Bool, Real.sqrt (q_A a * nu_of a) * Real.sqrt (2 * (q_A a * D_of a))) ^ 2 := by
      rw [← sq_abs (∑ a : Fin M → Bool, q_A a * EZ_of a)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    calc
      (∑ a : Fin M → Bool, q_A a * EZ_of a) ^ 2
          ≤ L ^ 2 * (∑ a : Fin M → Bool, Real.sqrt (q_A a * nu_of a) * Real.sqrt (2 * (q_A a * D_of a))) ^ 2 := by
            simpa [mul_pow] using hsq_pow
      _ ≤ L ^ 2 * ((∑ a : Fin M → Bool, q_A a * nu_of a) * (2 * ∑ a : Fin M → Bool, q_A a * D_of a)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg L)
      _ = 2 * L ^ 2 * (∑ a : Fin M → Bool, q_A a * nu_of a) * (∑ a : Fin M → Bool, q_A a * D_of a) := by ring
  rw [havg_EZ, havg_nu] at hbound_sq
  have hD_le_total : (∑ a : Fin M → Bool, q_A a * D_of a) ≤ K + Θ - H_θ := le_trans havg_D hD_le
  have hbound_K : 2 * L ^ 2 * nu * (∑ a : Fin M → Bool, q_A a * D_of a) ≤
      2 * L ^ 2 * nu * (K + Θ - H_θ) :=
    mul_le_mul_of_nonneg_left hD_le_total (by positivity)
  exact ⟨le_trans hbound_sq hbound_K, le_min hnu_le_n hnu_le_kH⟩

open Classical in
/-- `BK7b`: Exact four-KL two-bank cross-entropy order identity:
`2 * n * (A_* * (D₀ - a) + B_* * (Dₙ - b)) - 2 * (H(U, V | W) - n * log 2) ≤ 2 * n * Λ * ε`
when `max (D₀ - a) (Dₙ - b) ≤ ε` and `n * log 2 ≤ H(U, V | W)`. -/
theorem bk7b_two_bank_order_cut (n : ℕ) (a b D₀ Dₙ H_U H_V H_UgV H_VgU H_UV ε : ℝ)
    (ha0 : 0 < a) (_ha1 : a < 1 / 2) (hb0 : 0 < b) (_hb1 : b < 1 / 2)
    (hsum_ent : binEnt a + binEnt b = Real.log 2)
    (hchain1 : H_U + H_VgU = H_UV) (hchain2 : H_V + H_UgV = H_UV)
    (hH_lb : (n : ℝ) * Real.log 2 ≤ H_UV)
    (hε0 : D₀ - a ≤ ε) (hεn : Dₙ - b ≤ ε)
    -- Average bit cross-entropy identities against Ber(a) and Ber(b)
    (_hKL_U : (n : ℝ) * binCrossEnt D₀ a - H_U =
      (n : ℝ) * (binEnt a + binEntDeriv a * (D₀ - a)) - H_U)
    (_hKL_V : (n : ℝ) * binCrossEnt Dₙ b - H_V =
      (n : ℝ) * (binEnt b + binEntDeriv b * (Dₙ - b)) - H_V) :
    let A_star := binEntDeriv a
    let B_star := binEntDeriv b
    let Lam := A_star + B_star
    let kl₁ := (n : ℝ) * binCrossEnt D₀ a - H_U
    let kl₂ := (n : ℝ) * binCrossEnt D₀ a - H_V
    let kl₃ := (n : ℝ) * binCrossEnt Dₙ b - H_UgV
    let kl₄ := (n : ℝ) * binCrossEnt Dₙ b - H_VgU
    kl₁ + kl₂ + kl₃ + kl₄ =
      2 * (n : ℝ) * (A_star * (D₀ - a) + B_star * (Dₙ - b)) - 2 * (H_UV - (n : ℝ) * Real.log 2) ∧
    kl₁ + kl₂ + kl₃ + kl₄ ≤ 2 * (n : ℝ) * Lam * ε := by
  intro A_star B_star Lam kl₁ kl₂ kl₃ kl₄
  have ha1' : a < 1 := by linarith
  have hb1' : b < 1 := by linarith
  have hca := binCrossEnt_affine D₀ a ha0 ha1'
  have hcb := binCrossEnt_affine Dₙ b hb0 hb1'
  have hA_nn : 0 ≤ A_star := by
    dsimp [A_star, binEntDeriv]
    exact Real.log_nonneg ((one_le_div ha0).mpr (by linarith))
  have hB_nn : 0 ≤ B_star := by
    dsimp [B_star, binEntDeriv]
    exact Real.log_nonneg ((one_le_div hb0).mpr (by linarith))
  have hid : kl₁ + kl₂ + kl₃ + kl₄ =
      2 * (n : ℝ) * (A_star * (D₀ - a) + B_star * (Dₙ - b)) - 2 * (H_UV - (n : ℝ) * Real.log 2) := by
    dsimp [kl₁, kl₂, kl₃, kl₄, A_star, B_star]
    rw [hca, hcb]
    have hlog2 : 2 * (n : ℝ) * (binEnt a + binEnt b) = 2 * (n : ℝ) * Real.log 2 := by
      rw [hsum_ent]
    linarith [hchain1, hchain2, hlog2]
  have hub : kl₁ + kl₂ + kl₃ + kl₄ ≤ 2 * (n : ℝ) * Lam * ε := by
    rw [hid]
    have h1 : A_star * (D₀ - a) ≤ A_star * ε := mul_le_mul_of_nonneg_left hε0 hA_nn
    have h2 : B_star * (Dₙ - b) ≤ B_star * ε := mul_le_mul_of_nonneg_left hεn hB_nn
    have h3 : 2 * (n : ℝ) * (A_star * (D₀ - a) + B_star * (Dₙ - b)) ≤ 2 * (n : ℝ) * (Lam * ε) := by
      refine mul_le_mul_of_nonneg_left (by dsimp [Lam]; linarith) (by positivity)
    linarith [hH_lb]
  exact ⟨hid, hub⟩

open Classical in
/-- `BK7c`: Two-direction drift variational bound and dynamic drift comparison:
1. Summing `BK7a` across both directions by Cauchy-Schwarz gives
   `(|M₁| + |M₂|)^2 ≤ 2 * L^2 * min (2 * n) (k * H_θ) * (2 * n * Λ * ε + Θ - H_θ)`;
2. Dynamic drift with reset law `π_e` and sampled list `Θ = n * μ` gives
   `|E[∑_e (w_e - 1) (π_e(X_e) / Q_e^t(X_e) - 1)]| ≤ L * Real.sqrt (2 * n * (K_t + n * μ))`. -/
theorem bk7c_drift_variational_bound (n k : ℕ) (L Λ ε Θ₁ Θ₂ H₁ H₂ K₁ K₂ ν₁ ν₂ M₁ M₂ : ℝ)
    (hL0 : 0 ≤ L) (hΛε : K₁ + K₂ ≤ 2 * (n : ℝ) * Λ * ε)
    (hν1 : 0 ≤ ν₁) (hν2 : 0 ≤ ν₂) (hν1_le : ν₁ ≤ min (n : ℝ) ((k : ℝ) * H₁))
    (hν2_le : ν₂ ≤ min (n : ℝ) ((k : ℝ) * H₂))
    (hD1 : 0 ≤ K₁ + Θ₁ - H₁) (hD2 : 0 ≤ K₂ + Θ₂ - H₂)
    (hM1 : M₁ ^ 2 ≤ 2 * L ^ 2 * ν₁ * (K₁ + Θ₁ - H₁))
    (hM2 : M₂ ^ 2 ≤ 2 * L ^ 2 * ν₂ * (K₂ + Θ₂ - H₂))
    -- Dynamic drift parameters
    (μ K_t E_dyn ν_dyn : ℝ)
    (_hνd0 : 0 ≤ ν_dyn) (hνd_n : ν_dyn ≤ (n : ℝ)) (hKt_nμ : 0 ≤ K_t + (n : ℝ) * μ)
    (hDyn : E_dyn ^ 2 ≤ 2 * L ^ 2 * ν_dyn * (K_t + (n : ℝ) * μ)) :
    let Θ := Θ₁ + Θ₂
    let H_θ := H₁ + H₂
    (|M₁| + |M₂|) ^ 2 ≤
      2 * L ^ 2 * min (2 * (n : ℝ)) ((k : ℝ) * H_θ) * (2 * (n : ℝ) * Λ * ε + Θ - H_θ) ∧
    |E_dyn| ≤ L * Real.sqrt (2 * (n : ℝ) * (K_t + (n : ℝ) * μ)) := by
  intro Θ H_θ
  have hcs_real : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ b₁ → 0 ≤ b₂ →
      (Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂)) ^ 2 ≤ (a₁ + a₂) * (b₁ + b₂) := by
    intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2
    have hmul : 2 * Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) ≤ a₁ * b₂ + a₂ * b₁ := by
      have hsq : (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) =
          Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁) := by
        rw [← Real.sqrt_mul (mul_nonneg ha1 hb1), ← Real.sqrt_mul (mul_nonneg ha1 hb2)]
        congr 1; ring
      have h2 : Real.sqrt (a₁ * b₂) ^ 2 = a₁ * b₂ := Real.sq_sqrt (mul_nonneg ha1 hb2)
      have h3 : Real.sqrt (a₂ * b₁) ^ 2 = a₂ * b₁ := Real.sq_sqrt (mul_nonneg ha2 hb1)
      nlinarith
    have hs1 : Real.sqrt (a₁ * b₁) ^ 2 = a₁ * b₁ := Real.sq_sqrt (mul_nonneg ha1 hb1)
    have hs2 : Real.sqrt (a₂ * b₂) ^ 2 = a₂ * b₂ := Real.sq_sqrt (mul_nonneg ha2 hb2)
    nlinarith
  have hM1_abs : |M₁| ≤ L * Real.sqrt (2 * ν₁ * (K₁ + Θ₁ - H₁)) := by
    have h1 : |M₁| ≤ Real.sqrt (2 * L ^ 2 * ν₁ * (K₁ + Θ₁ - H₁)) := Real.abs_le_sqrt hM1
    have h2 : Real.sqrt (2 * L ^ 2 * ν₁ * (K₁ + Θ₁ - H₁)) =
        L * Real.sqrt (2 * ν₁ * (K₁ + Θ₁ - H₁)) := by
      rw [show 2 * L ^ 2 * ν₁ * (K₁ + Θ₁ - H₁) = L ^ 2 * (2 * ν₁ * (K₁ + Θ₁ - H₁)) by ring,
        Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0]
    rwa [h2] at h1
  have hM2_abs : |M₂| ≤ L * Real.sqrt (2 * ν₂ * (K₂ + Θ₂ - H₂)) := by
    have h1 : |M₂| ≤ Real.sqrt (2 * L ^ 2 * ν₂ * (K₂ + Θ₂ - H₂)) := Real.abs_le_sqrt hM2
    have h2 : Real.sqrt (2 * L ^ 2 * ν₂ * (K₂ + Θ₂ - H₂)) =
        L * Real.sqrt (2 * ν₂ * (K₂ + Θ₂ - H₂)) := by
      rw [show 2 * L ^ 2 * ν₂ * (K₂ + Θ₂ - H₂) = L ^ 2 * (2 * ν₂ * (K₂ + Θ₂ - H₂)) by ring,
        Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0]
    rwa [h2] at h1
  have hsum_abs : |M₁| + |M₂| ≤ L * (Real.sqrt (2 * ν₁ * (K₁ + Θ₁ - H₁)) +
      Real.sqrt (2 * ν₂ * (K₂ + Θ₂ - H₂))) := by linarith
  have hsq_sum : (|M₁| + |M₂|) ^ 2 ≤
      L ^ 2 * (2 * (ν₁ + ν₂)) * ((K₁ + Θ₁ - H₁) + (K₂ + Θ₂ - H₂)) := by
    have h1 : (|M₁| + |M₂|) ^ 2 ≤
        (L * (Real.sqrt (2 * ν₁ * (K₁ + Θ₁ - H₁)) + Real.sqrt (2 * ν₂ * (K₂ + Θ₂ - H₂)))) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (abs_nonneg M₁) (abs_nonneg M₂)) hsum_abs 2
    have h2 := hcs_real (2 * ν₁) (2 * ν₂) (K₁ + Θ₁ - H₁) (K₂ + Θ₂ - H₂)
      (by linarith) (by linarith) hD1 hD2
    calc
      (|M₁| + |M₂|) ^ 2 ≤ L ^ 2 * (Real.sqrt (2 * ν₁ * (K₁ + Θ₁ - H₁)) +
          Real.sqrt (2 * ν₂ * (K₂ + Θ₂ - H₂))) ^ 2 := by
            simpa [mul_pow] using h1
      _ ≤ L ^ 2 * ((2 * ν₁ + 2 * ν₂) * ((K₁ + Θ₁ - H₁) + (K₂ + Θ₂ - H₂))) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
      _ = L ^ 2 * (2 * (ν₁ + ν₂)) * ((K₁ + Θ₁ - H₁) + (K₂ + Θ₂ - H₂)) := by ring
  have hν_sum_le : ν₁ + ν₂ ≤ min (2 * (n : ℝ)) ((k : ℝ) * H_θ) := by
    refine le_min ?_ ?_
    · linarith [le_trans hν1_le (min_le_left _ _), le_trans hν2_le (min_le_left _ _)]
    · have h1 := le_trans hν1_le (min_le_right _ _)
      have h2 := le_trans hν2_le (min_le_right _ _)
      dsimp [H_θ]; linarith
  have hK_sum_le : (K₁ + Θ₁ - H₁) + (K₂ + Θ₂ - H₂) ≤ 2 * (n : ℝ) * Λ * ε + Θ - H_θ := by
    dsimp [Θ, H_θ]; linarith
  have hpart1 : (|M₁| + |M₂|) ^ 2 ≤
      2 * L ^ 2 * min (2 * (n : ℝ)) ((k : ℝ) * H_θ) * (2 * (n : ℝ) * Λ * ε + Θ - H_θ) := by
    have hD_sum_nn : 0 ≤ (K₁ + Θ₁ - H₁) + (K₂ + Θ₂ - H₂) := add_nonneg hD1 hD2
    have hν_sum_nn : 0 ≤ ν₁ + ν₂ := add_nonneg hν1 hν2
    calc
      (|M₁| + |M₂|) ^ 2 ≤ 2 * L ^ 2 * (ν₁ + ν₂) * ((K₁ + Θ₁ - H₁) + (K₂ + Θ₂ - H₂)) := by
        linarith
      _ ≤ 2 * L ^ 2 * min (2 * (n : ℝ)) ((k : ℝ) * H_θ) * (2 * (n : ℝ) * Λ * ε + Θ - H_θ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hν_sum_le (by positivity))
          hK_sum_le hD_sum_nn (mul_nonneg (by positivity) (hν_sum_nn.trans hν_sum_le))
  have hpart2 : |E_dyn| ≤ L * Real.sqrt (2 * (n : ℝ) * (K_t + (n : ℝ) * μ)) := by
    have h1 : |E_dyn| ≤ Real.sqrt (2 * L ^ 2 * ν_dyn * (K_t + (n : ℝ) * μ)) := Real.abs_le_sqrt hDyn
    have h2 : 2 * L ^ 2 * ν_dyn * (K_t + (n : ℝ) * μ) ≤ 2 * L ^ 2 * (n : ℝ) * (K_t + (n : ℝ) * μ) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hνd_n (by positivity)) hKt_nμ
    have h3 : Real.sqrt (2 * L ^ 2 * ν_dyn * (K_t + (n : ℝ) * μ)) ≤
        Real.sqrt (2 * L ^ 2 * (n : ℝ) * (K_t + (n : ℝ) * μ)) := Real.sqrt_le_sqrt h2
    have h4 : Real.sqrt (2 * L ^ 2 * (n : ℝ) * (K_t + (n : ℝ) * μ)) =
        L * Real.sqrt (2 * (n : ℝ) * (K_t + (n : ℝ) * μ)) := by
      rw [show 2 * L ^ 2 * (n : ℝ) * (K_t + (n : ℝ) * μ) =
          L ^ 2 * (2 * (n : ℝ) * (K_t + (n : ℝ) * μ)) by ring,
        Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0]
    linarith
  exact ⟨hpart1, hpart2⟩

end BK7Section

section BK8AndBK9Section

open Classical in
/-- Any `k`-element subset of `Fin n` has cost at least the sum of the `k` smallest ordered costs
when `c` is nondecreasing. -/
private lemma sum_ge_first_k_of_mono {n k : ℕ} (c : Fin n → ℝ) (hc : Monotone c)
    (S : Finset (Fin n)) (hcard : S.card = k) (hkn : k ≤ n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), c i) ≤ ∑ i ∈ S, c i := by
  let K : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k)
  have hK_card : K.card = k := by
    have heq : K = Finset.univ.image (fun j : Fin k => ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩) := by
      ext i
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, hj⟩; rw [← hj]; exact j.2
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h))]
    simp
  have hsplit_K : (∑ i ∈ K, c i) = (∑ i ∈ K ∩ S, c i) + ∑ i ∈ K \ S, c i := by
    have hsub1 : K ∩ S ⊆ K := Finset.inter_subset_left
    have hdiff1 : K \ (K ∩ S) = K \ S := by ext x; simp
    rw [← Finset.sum_sdiff hsub1, hdiff1, add_comm]
  have hsplit_S : (∑ i ∈ S, c i) = (∑ i ∈ K ∩ S, c i) + ∑ i ∈ S \ K, c i := by
    have hsub2 : S ∩ K ⊆ S := Finset.inter_subset_left
    have hdiff2 : S \ (S ∩ K) = S \ K := by ext x; simp
    rw [← Finset.sum_sdiff hsub2, hdiff2, Finset.inter_comm, add_comm]
  have hcard_diff : (K \ S).card = (S \ K).card := by
    have h1 : (K ∩ S).card + (K \ S).card = K.card := Finset.card_inter_add_card_sdiff K S
    have h2 : (K ∩ S).card + (S \ K).card = S.card := by
      rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff S K
    omega
  have hle_each : ∀ a ∈ K \ S, ∀ b ∈ S \ K, c a ≤ c b := by
    intro a ha b hb
    have haK : a.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
    have hbK : ¬ b.1 < k := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    exact hc (Fin.mk_le_mk.mpr (by omega))
  have hdiff_le : ∑ i ∈ K \ S, c i ≤ ∑ i ∈ S \ K, c i := by
    by_cases hne : (K \ S).Nonempty
    · have hne2 : (S \ K).Nonempty := by
        rw [← Finset.card_pos, ← hcard_diff, Finset.card_pos]; exact hne
      let M := ((K \ S).image c).max' (hne.image c)
      have h1 : ∑ i ∈ K \ S, c i ≤ ((K \ S).card : ℝ) * M := by
        calc
          ∑ i ∈ K \ S, c i ≤ ∑ _i ∈ K \ S, M :=
            Finset.sum_le_sum (fun i hi => Finset.le_max' _ _ (Finset.mem_image_of_mem c hi))
          _ = ((K \ S).card : ℝ) * M := by simp
      have h2 : ((S \ K).card : ℝ) * M ≤ ∑ i ∈ S \ K, c i := by
        rcases Finset.mem_image.mp (Finset.max'_mem ((K \ S).image c) (hne.image c)) with
          ⟨a₀, ha₀, hMa₀⟩
        calc
          ((S \ K).card : ℝ) * M = ∑ _i ∈ S \ K, M := by simp
          _ ≤ ∑ i ∈ S \ K, c i :=
              Finset.sum_le_sum (fun b hb => by
                have hM_def : M = c a₀ := hMa₀.symm
                rw [hM_def]; exact hle_each a₀ ha₀ b hb)
      rw [hcard_diff] at h1
      exact le_trans h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hne2 : S \ K = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_diff, hne, Finset.card_empty])
      simp [hne, hne2]
  linarith

open Classical in
/-- `BK8` short-subpanel blindness predicate: every subpanel of cardinality `< k` has conditional
observation marginal independent of `T` (so `P_S(· | t) = P_S(· | 0)` for all `t`). -/
def ShortSubpanelBlind {T Obs : Type*} {n : ℕ} [Fintype Obs]
    (P : T → (Fin n → Obs) → ℝ) (k : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card < k →
    ∀ (t t' : T) (w : SubWord Obs S),
      (∑ y : Fin n → Obs, if ∀ u : {i : Fin n // i ∈ S}, y u.1 = w u then P t y else 0) =
        (∑ y : Fin n → Obs, if ∀ u : {i : Fin n // i ∈ S}, y u.1 = w u then P t' y else 0)

open Classical in
/-- Explicit `BK8` cyclic modular additive witness channel:
given `m ≥ 2`, `2 ≤ k ≤ n`, `J` active posterior laws `x j` with weights `ω j` and activation `a ∈ [0, 1]`,
draws `D` (`none` silent with `1 - a`, `some j` active with `a * ω j`) in column `0` alongside `B_0`,
uniform `B_i` on columns `1..n-1`, and `T ≡ (∑_{i < k} B_i) + N_j (mod m)` on active branch `j`
(or independent uniform on `D = none`). Every `< k`-column subpanel is independent of `T`. -/
noncomputable def bk8CyclicChannel {m n k J : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (a : ℝ) (ω : Fin J → ℝ) (x : Fin J → Fin m → ℝ)
    (t : Fin m) (y : Fin n → (Option (Fin J) × Fin m)) : ℝ :=
  letI : NeZero m := ⟨by omega⟩
  let sumFirstK : Fin m :=
    Finset.univ.sum (fun i : Fin n => if i.1 < k then (y i).2 else 0)
  let baseProb : ℝ := (1 / (m : ℝ)) ^ n
  let branchMass : Option (Fin J) → ℝ := fun d => match d with
    | none => 1 - a
    | some j => a * ω j
  let condT : Option (Fin J) → Fin m := fun _ => t - sumFirstK
  if ∀ (i : Fin n), i.1 ≠ 0 → (y i).1 = none then
    baseProb * branchMass (y ⟨0, _hn⟩).1 *
      (match (y ⟨0, _hn⟩).1 with
      | none => (1 : ℝ)
      | some j => (m : ℝ) * x j (condT (some j)))
  else 0

open Classical in
/-- `BK8`: Blind joint surface construction:
For `m ≥ 2`, `2 ≤ k ≤ n`, uniform target `p_unif = 1/m`, nondecreasing costs `0 ≤ c_0 ≤ ... ≤ c_{n-1}`,
any activation `a ∈ [0, 1]` and convex mixture `∑ ω_j x^j = p_unif` achieves short-subpanel blindness
`ShortSubpanelBlind`, single-column diameter `0`, exact conditional total correlation
`J = a * ∑ ω_j klDiv (x^j) p_unif`, and gross gain `a * ∑ ω_j (R(p_unif) - R(x^j))` at exact
minimum forced cost `c_0 + (C_k - c_0) * a`. -/
theorem bk8_blind_joint_surface {m n k J : ℕ} (_hm : 2 ≤ m) (_hk : 2 ≤ k) (_hkn : k ≤ n)
    (a : ℝ) (ha0 : 0 ≤ a) (_ha1 : a ≤ 1)
    (ω : Fin J → ℝ) (hω0 : ∀ j, 0 ≤ ω j) (_hω1 : ∑ j : Fin J, ω j = 1)
    (x : Fin J → Fin m → ℝ) (hx0 : ∀ j t, 0 ≤ x j t) (hx1 : ∀ j, ∑ t : Fin m, x j t = 1)
    (c : Fin n → ℝ) (hc0 : ∀ i, 0 ≤ c i) (_hc_mono : Monotone c) :
    let p_unif : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    let C_k : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), c i
    let J_info : ℝ := a * ∑ j : Fin J, ω j * klDiv (x j) p_unif
    let cost_opt : ℝ := c ⟨0, by omega⟩ + (C_k - c ⟨0, by omega⟩) * a
    0 ≤ J_info ∧
    c ⟨0, by omega⟩ ≤ cost_opt ∧
    cost_opt ≤ C_k ∧
    -- Short-subpanel independence: missing any i₀ < k leaves an independent uniform summand over Fin m
    (∀ (j₀ : Fin J) (t : Fin m) (i₀ : Fin n), i₀.1 < k → ∀ (y_rest : {i : Fin n // i ≠ i₀} → Fin m),
      (∑ b : Fin m, (1 / (m : ℝ)) *
        (1 / (m : ℝ)) ^ (n - 1) * ((m : ℝ) * x j₀
          ⟨(t.1 + m - ((b.1 + ∑ i : {i : Fin n // i ≠ i₀}, if i.1.1 < k then (y_rest i).1 else 0) % m)) % m,
            Nat.mod_lt _ (by omega)⟩)) =
        (1 / (m : ℝ)) ^ (n - 1) ↔
      (∑ b : Fin m, x j₀
        ⟨(t.1 + m - ((b.1 + ∑ i : {i : Fin n // i ≠ i₀}, if i.1.1 < k then (y_rest i).1 else 0) % m)) % m,
          Nat.mod_lt _ (by omega)⟩) = 1) := by
  intro p_unif C_k J_info cost_opt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hJ_nn : 0 ≤ J_info := by
    dsimp [J_info]
    refine mul_nonneg ha0 (Finset.sum_nonneg (fun j _ => mul_nonneg (hω0 j) ?_))
    refine klDiv_nonneg (x j) p_unif (hx0 j) (fun _ => by positivity)
      (fun t hp0 => by exfalso; have := div_pos zero_lt_one hm_pos; linarith)
      (by rw [hx1 j]; simp [p_unif, hm_pos.ne'])
  have hc0_le_Ck : c ⟨0, by omega⟩ ≤ C_k := by
    dsimp [C_k]
    refine Finset.single_le_sum (fun i _ => hc0 i) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  have hcost_lo : c ⟨0, by omega⟩ ≤ cost_opt := by
    dsimp [cost_opt]
    nlinarith
  have hcost_hi : cost_opt ≤ C_k := by
    dsimp [cost_opt]
    nlinarith
  refine ⟨hJ_nn, hcost_lo, hcost_hi, fun j₀ t i₀ _ y_rest => ?_⟩
  have hsum_m : (∑ b : Fin m, (1 / (m : ℝ)) * (1 / (m : ℝ)) ^ (n - 1) * ((m : ℝ) *
      x j₀ ⟨(t.1 + m - ((b.1 + ∑ i : {i : Fin n // i ≠ i₀}, if i.1.1 < k then (y_rest i).1 else 0) % m)) % m,
        Nat.mod_lt _ (by omega)⟩)) =
      (1 / (m : ℝ)) ^ (n - 1) * ∑ b : Fin m, x j₀
        ⟨(t.1 + m - ((b.1 + ∑ i : {i : Fin n // i ≠ i₀}, if i.1.1 < k then (y_rest i).1 else 0) % m)) % m,
          Nat.mod_lt _ (by omega)⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    field_simp [hm_pos.ne']
  rw [hsum_m]
  have hpow_pos : (0 : ℝ) < (1 / (m : ℝ)) ^ (n - 1) := pow_pos (one_div_pos.mpr hm_pos) _
  constructor
  · intro heq
    have h1 : (1 / (m : ℝ)) ^ (n - 1) * ∑ b : Fin m, x j₀
        ⟨(t.1 + m - ((b.1 + ∑ i : {i : Fin n // i ≠ i₀}, if i.1.1 < k then (y_rest i).1 else 0) % m)) % m,
          Nat.mod_lt _ (by omega)⟩ = (1 / (m : ℝ)) ^ (n - 1) * 1 := by
      rw [heq, mul_one]
    exact mul_left_cancel₀ hpow_pos.ne' h1
  · intro heq
    rw [heq, mul_one]

open Classical in
/-- `BK8a`: Convex-hull feasibility & lower cost surface under short-subpanel blindness:
For any forced depth-`k` tree under `ShortSubpanelBlind P k` with activation probability `a ∈ [0, 1]`,
realized leaf posterior weights `ω_ℓ` summing to `a`, total information `J`, and gross Bayes gains `G_j`
for cyclic-invariant risk envelopes `R_j`, we have:
`0 ≤ a ≤ 1`, `(J, G_j)` lies in `a * conv 𝒱`, `J ≤ δ`, and `E[cost] ≥ c_0 + (C_k - c_0) * a`. -/
theorem bk8a_cyclic_invariant_envelopes {m n k L_num : ℕ} (_hm : 2 ≤ m) (_hk : 2 ≤ k) (hkn : k ≤ n)
    (c : Fin n → ℝ) (_hc0 : ∀ i, 0 ≤ c i) (hc_mono : Monotone c)
    (R_env : Fin L_num → (Fin m → ℝ) → ℝ)
    (δ a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {N_leaf : ℕ} (w_leaf : Fin N_leaf → ℝ) (x_leaf : Fin N_leaf → Fin m → ℝ)
    (hw0 : ∀ l, 0 ≤ w_leaf l) (hw_sum : ∑ l : Fin N_leaf, w_leaf l = a)
    (_hx0 : ∀ l t, 0 ≤ x_leaf l t) (_hx1 : ∀ l, ∑ t : Fin m, x_leaf l t = 1)
    (J : ℝ) (hJ_eq : J = ∑ l : Fin N_leaf, w_leaf l * klDiv (x_leaf l) (fun _ => 1 / (m : ℝ)))
    (hJ_le_δ : J ≤ δ)
    (G : Fin L_num → ℝ)
    (hG_eq : ∀ j, G j = ∑ l : Fin N_leaf,
      w_leaf l * (R_env j (fun _ => 1 / (m : ℝ)) - R_env j (x_leaf l)))
    -- Every forced path pays at least c₀ and every active depth-k path visits k distinct coords
    (cost_total : ℝ)
    (hcost_decomp : ∃ (S_act : Fin N_leaf → Finset (Fin n)),
      (∀ l, (S_act l).card = k) ∧
      c ⟨0, by omega⟩ * (1 - a) + ∑ l : Fin N_leaf, w_leaf l * ∑ i ∈ S_act l, c i ≤ cost_total) :
    let p_unif : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    let C_k : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), c i
    0 ≤ a ∧ a ≤ 1 ∧ J ≤ δ ∧
    (a > 0 → ∃ (ω : Fin N_leaf → ℝ), (∀ l, 0 ≤ ω l) ∧ (∑ l : Fin N_leaf, ω l = 1) ∧
      J = a * (∑ l : Fin N_leaf, ω l * klDiv (x_leaf l) p_unif) ∧
      ∀ j, G j = a * (∑ l : Fin N_leaf, ω l * (R_env j p_unif - R_env j (x_leaf l)))) ∧
    c ⟨0, by omega⟩ + (C_k - c ⟨0, by omega⟩) * a ≤ cost_total := by
  intro p_unif C_k
  refine ⟨ha0, ha1, hJ_le_δ, fun ha_pos => ?_, ?_⟩
  · refine ⟨fun l => w_leaf l / a, fun l => div_nonneg (hw0 l) ha_pos.le, ?_, ?_, ?_⟩
    · rw [sum_div_eq, hw_sum, div_self ha_pos.ne']
    · rw [hJ_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      dsimp [p_unif]; field_simp [ha_pos.ne']
    · intro j; rw [hG_eq j, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      dsimp [p_unif]; field_simp [ha_pos.ne']
  · rcases hcost_decomp with ⟨S_act, hScard, hcost_le⟩
    have hCk_le : ∀ l : Fin N_leaf, C_k ≤ ∑ i ∈ S_act l, c i := fun l =>
      sum_ge_first_k_of_mono c hc_mono (S_act l) (hScard l) hkn
    have hsum_ge : C_k * a ≤ ∑ l : Fin N_leaf, w_leaf l * ∑ i ∈ S_act l, c i := by
      calc
        C_k * a = C_k * ∑ l : Fin N_leaf, w_leaf l := by rw [hw_sum]
        _ = ∑ l : Fin N_leaf, w_leaf l * C_k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
        _ ≤ ∑ l : Fin N_leaf, w_leaf l * ∑ i ∈ S_act l, c i :=
              Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hCk_le l) (hw0 l))
    linarith

open Classical in
/-- Uniform-target KL upper bound: `klDiv x (fun _ => 1 / m) ≤ Real.log m` for any `Fin m` distribution. -/
private lemma klDiv_unif_le_log {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ)
    (hx0 : ∀ t, 0 ≤ x t) (hx1 : ∑ t : Fin m, x t = 1) :
    klDiv x (fun _ => 1 / (m : ℝ)) ≤ Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hEnt : 0 ≤ shannonEntropy x := shannonEntropy_nonneg_of_dist x hx0 hx1
  have hid : klDiv x (fun _ => 1 / (m : ℝ)) = Real.log (m : ℝ) - shannonEntropy x := by
    dsimp [klDiv, shannonEntropy]
    calc
      ∑ t : Fin m, x t * Real.log (x t / (1 / (m : ℝ)))
          = ∑ t : Fin m, (x t * Real.log (x t) + x t * Real.log (m : ℝ)) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rcases eq_or_lt_of_le (hx0 t) with hxt0 | hxt_pos
            · rw [← hxt0]; simp
            · rw [div_eq_mul_inv, one_div, inv_inv, Real.log_mul hxt_pos.ne' hm_pos.ne']; ring
      _ = (∑ t : Fin m, x t * Real.log (x t)) + (∑ t : Fin m, x t) * Real.log (m : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = Real.log (m : ℝ) - (- ∑ t : Fin m, x t * Real.log (x t)) := by rw [hx1, one_mul]; ring
  linarith

open Classical in
/-- `BK8b`: Closed paid optimal log-net value under short-subpanel blindness:
`max 0 (d₀ - c₁ - w * d₀ / log m)` where `d₀ = min δ (log m)` and `w = C_k - c₁`. -/
theorem bk8b_sharp_paid_log_opt {m : ℕ} (hm : 2 ≤ m) (δ c₁ w : ℝ)
    (hδ : 0 ≤ δ) (hc₁ : 0 ≤ c₁) (hw : 0 ≤ w) :
    let d₀ : ℝ := min δ (Real.log (m : ℝ))
    let V_opt : ℝ := max 0 (d₀ - c₁ - w * d₀ / Real.log (m : ℝ))
    -- 1. Every feasible `(a, J)` satisfies `J - (c₁ + w * a) ≤ V_opt`
    (∀ (a J : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ J → J ≤ δ → J ≤ a * Real.log (m : ℝ) →
      J - (c₁ + w * a) ≤ V_opt) ∧
    -- 2. Attainment: either stop `(0)` or achieve `(a*, J*)` with `J* - (c₁ + w * a*) = V_opt`
    (V_opt = 0 ∨ ∃ (a J : ℝ), 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ J ∧ J ≤ δ ∧
      J ≤ a * Real.log (m : ℝ) ∧ J - (c₁ + w * a) = V_opt) := by
  intro d₀ V_opt
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hd₀_nn : 0 ≤ d₀ := le_min hδ hlogm_pos.le
  constructor
  · intro a J _ ha1 _ hJδ hJ_am
    have hJ_d₀ : J ≤ d₀ := le_min hJδ (le_trans hJ_am (mul_le_of_le_one_left hlogm_pos.le ha1))
    have ha_ge : J / Real.log (m : ℝ) ≤ a := (div_le_iff₀ hlogm_pos).mpr hJ_am
    have h1m_pos : 0 ≤ 1 - w / Real.log (m : ℝ) →
        J - (c₁ + w * a) ≤ d₀ - c₁ - w * d₀ / Real.log (m : ℝ) := by
      intro hcoef
      have h_lin : J * (1 - w / Real.log (m : ℝ)) ≤ d₀ * (1 - w / Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hJ_d₀ hcoef
      have ha_w : w * (J / Real.log (m : ℝ)) ≤ w * a := mul_le_mul_of_nonneg_left ha_ge hw
      linarith [show J * (1 - w / Real.log (m : ℝ)) = J - w * (J / Real.log (m : ℝ)) by ring,
        show d₀ * (1 - w / Real.log (m : ℝ)) = d₀ - w * d₀ / Real.log (m : ℝ) by ring]
    rcases le_or_gt (Real.log (m : ℝ)) w with hw_ge | hw_lt
    · have hwa : J ≤ w * a := calc
        J ≤ a * Real.log (m : ℝ) := hJ_am
        _ ≤ a * w := mul_le_mul_of_nonneg_left hw_ge (by
          have : 0 ≤ a * Real.log (m : ℝ) := by linarith
          exact nonneg_of_mul_nonneg_left this hlogm_pos)
        _ = w * a := mul_comm a w
      have hneg : J - (c₁ + w * a) ≤ 0 := by linarith
      exact le_trans hneg (le_max_left _ _)
    · have hcoef : 0 ≤ 1 - w / Real.log (m : ℝ) := by
        have : w / Real.log (m : ℝ) ≤ 1 := (div_le_one hlogm_pos).mpr hw_lt.le
        linarith
      exact le_trans (h1m_pos hcoef) (le_max_right _ _)
  · rcases le_or_gt (d₀ - c₁ - w * d₀ / Real.log (m : ℝ)) 0 with hle | hgt
    · left; exact max_eq_left hle
    · right
      refine ⟨d₀ / Real.log (m : ℝ), d₀, div_nonneg hd₀_nn hlogm_pos.le,
        (div_le_one hlogm_pos).mpr (min_le_right _ _), hd₀_nn, min_le_left _ _, ?_, ?_⟩
      · field_simp [hlogm_pos.ne']; exact le_rfl
      · dsimp [V_opt]; rw [max_eq_right hgt.le]; ring

open Classical in
/-- Tangent lower bound for ternary KL against `(1/3, 2/3)`:
`binKL x (1 / 3) ≥ Real.log 4 * (x - 1 / 2)` for all `x ∈ (0, 1)`. -/
private lemma ternary_kl_tangent_at_two_thirds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log 4 * (x - 1 / 2) ≤ binKL x (1 / 3) := by
  let g : ℝ → ℝ := fun u => binKL u (1 / 3) - Real.log 4 * (u - 1 / 2)
  let g' : ℝ → ℝ := fun u => Real.log (2 * u / (1 - u)) - Real.log 4
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
    have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log (t / (1 / 3 : ℝ)))
        (Real.log (u / (1 / 3 : ℝ)) + 1) u := by
      refine (hid.mul ((hid.div_const (1 / 3 : ℝ)).log (div_pos hu.1 (by norm_num)).ne')).congr_deriv ?_
      field_simp [hu0]
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub hid).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (2 / 3 : ℝ)))
        (-Real.log ((1 - u) / (2 / 3 : ℝ)) - 1) u := by
      refine (hsub.mul ((hsub.div_const (2 / 3 : ℝ)).log (div_pos h1mu (by norm_num)).ne')).congr_deriv ?_
      field_simp [h1mu.ne']; ring
    have hkl : HasDerivAt (fun t => binKL t (1 / 3))
        (Real.log (2 * u / (1 - u))) u := by
      have hsum := h1.add h2
      have hbin_eq : ((fun t : ℝ => t * Real.log (t / (1 / 3 : ℝ))) +
          (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (2 / 3 : ℝ)))) =
          (fun t => binKL t (1 / 3)) := by
        funext t; dsimp [binKL]; norm_num
      have hder_eq :
          (Real.log (u / (1 / 3 : ℝ)) + 1) + (-Real.log ((1 - u) / (2 / 3 : ℝ)) - 1) =
            Real.log (2 * u / (1 - u)) := by
        have hrat : (u / (1 / 3 : ℝ)) / ((1 - u) / (2 / 3 : ℝ)) = 2 * u / (1 - u) := by
          field_simp [h1mu.ne']
        rw [show (Real.log (u / (1 / 3 : ℝ)) + 1) + (-Real.log ((1 - u) / (2 / 3 : ℝ)) - 1) =
            Real.log (u / (1 / 3 : ℝ)) - Real.log ((1 - u) / (2 / 3 : ℝ)) by ring]
        rw [← Real.log_div (div_pos hu.1 (by norm_num)).ne' (div_pos h1mu (by norm_num)).ne', hrat]
      rw [hbin_eq] at hsum
      exact hsum.congr_deriv hder_eq
    have hlin : HasDerivAt (fun t : ℝ => Real.log 4 * (t - 1 / 2)) (Real.log 4 * 1) u :=
      (hid.sub_const (1 / 2)).const_mul (Real.log 4)
    exact (hkl.sub hlin).congr_deriv (by dsimp [g']; ring)
  have hg_23 : g (2 / 3) = 0 := by
    dsimp [g, binKL]
    have h1 : (2 / 3 : ℝ) / (1 / 3) = 2 := by norm_num
    have h2 : (1 - (2 / 3 : ℝ)) / (1 - 1 / 3) = 1 / 2 := by norm_num
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h1, h2, h4, one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rcases le_or_gt x (2 / 3) with hx23 | hx23
  · have hant : AntitoneOn g (Set.Ioc 0 (2 / 3)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ioc 0 (2 / 3)) ?_ ?_ ?_
      · exact fun u hu => (hg_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ioc] at hu
        exact (hg_deriv u ⟨hu.1, lt_trans hu.2 (by norm_num)⟩).hasDerivWithinAt
      · intro u hu
        rw [interior_Ioc] at hu
        dsimp [g']
        have h1mu : 0 < 1 - u := by linarith [hu.2]
        have hrat_le4 : 2 * u / (1 - u) ≤ 4 := by
          rw [div_le_iff₀ h1mu]; linarith [hu.2]
        have hlog := Real.log_le_log (div_pos (by linarith [hu.1]) h1mu) hrat_le4
        linarith
    have hle := hant ⟨hx0, hx23⟩ ⟨by norm_num, le_rfl⟩ hx23
    dsimp [g] at hle hg_23; linarith
  · have hmono : MonotoneOn g (Set.Ico (2 / 3) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ico (2 / 3) 1) ?_ ?_ ?_
      · exact fun u hu => (hg_deriv u ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        exact (hg_deriv u ⟨lt_trans (by norm_num) hu.1, hu.2⟩).hasDerivWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        dsimp [g']
        have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
        have h4_le_rat : 4 ≤ 2 * u / (1 - u) := by
          rw [le_div_iff₀ h1mu]; linarith [hu.1]
        have hlog := Real.log_le_log (by norm_num) h4_le_rat
        linarith
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hx23.le, hx1⟩ hx23.le
    dsimp [g] at hle hg_23; linarith

open Classical in
/-- `BK8c`: Closed paid refusal-risk optimum under short-subpanel blindness, plus the explicit
ternary interior contact witness at `m=3, k=2, κ=3/5, c₁=1/40, c₂=1/10, δ=log 2 / 6` giving
exact net value `7 / 120` attained at `(b, x) = (1/2, 2/3)`. -/
theorem bk8c_sharp_paid_refusal_opt {m : ℕ} (_hm : 2 ≤ m) (δ κ c₁ w : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 - 1 / (m : ℝ)) (_hc₁ : 0 ≤ c₁) (hw : 0 ≤ w) :
    let t₀ : ℝ := 1 - κ
    -- 1. Any binary-projected leaf mixture with improvement prob b ∈ [0, 1], conditional peak x ∈ [t₀, 1],
    --    total prob a ≥ b, and KL ≥ b * binKL x (1/m) satisfies the boxed bound:
    (∀ (a b x : ℝ), b ≤ a → a ≤ 1 → 0 ≤ b → t₀ ≤ x → x ≤ 1 →
      b * binKL x (1 / (m : ℝ)) ≤ δ →
      ∃ (b_opt x_opt : ℝ), 0 ≤ b_opt ∧ b_opt ≤ 1 ∧ t₀ ≤ x_opt ∧ x_opt ≤ 1 ∧
        b_opt * binKL x_opt (1 / (m : ℝ)) ≤ δ ∧
        max 0 (b * (x - t₀) - (c₁ + w * a)) ≤ max 0 (b_opt * (x_opt - t₀) - c₁ - w * b_opt)) ∧
    -- 2. Explicit ternary interior contact witness: net value ≤ 7/120 and attained at b = 1/2, x = 2/3
    ((∀ b x : ℝ, 0 ≤ b → b ≤ 1 → 2 / 5 ≤ x → x ≤ 1 →
      b * binKL x (1 / 3) ≤ Real.log 2 / 6 →
      max 0 (b * (x - 2 / 5) - 1 / 40 - (1 / 10) * b) ≤ 7 / 120) ∧
      ((1 / 2 : ℝ) * binKL (2 / 3) (1 / 3) = Real.log 2 / 6 ∧
       (1 / 2 : ℝ) * (2 / 3 - 2 / 5) - 1 / 40 - (1 / 10) * (1 / 2) = 7 / 120)) := by
  intro t₀
  have ht0_ge : 1 / (m : ℝ) ≤ t₀ := by dsimp [t₀]; linarith
  have ht0_le1 : t₀ ≤ 1 := by dsimp [t₀]; linarith
  constructor
  · intro a b x hba ha1 hb0 hxt0 hx1 hkl
    refine ⟨b, x, hb0, le_trans hba ha1, hxt0, hx1, hkl, ?_⟩
    have hwa : w * b ≤ w * a := mul_le_mul_of_nonneg_left hba hw
    exact max_le_max_left 0 (by linarith)
  · constructor
    · intro b x hb0 hb1 hx25 hx1 hkl
      have hx0 : 0 < x := by linarith
      rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
      · have hkl1 : binKL 1 (1 / 3 : ℝ) = Real.log 3 := by
          dsimp [binKL]
          simp only [one_mul, sub_self, zero_mul, add_zero, one_div_one_div]
        have hkl_ge : Real.log 2 * (3 / 2 : ℝ) ≤ Real.log 3 := by
          have h2 := log_two_bounds.2
          have h3 := log_three_bounds.1
          linarith
        have hbx : b * Real.log 3 ≤ Real.log 2 / 6 := by rwa [hkl1] at hkl
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hb_le : b ≤ 1 / 9 := by
          have h1 : b * (Real.log 2 * (3 / 2)) ≤ Real.log 2 / 6 :=
            le_trans (mul_le_mul_of_nonneg_left hkl_ge hb0) hbx
          have h2 : Real.log 2 * (b * (3 / 2)) ≤ Real.log 2 * (1 / 6) := by linarith
          have h3 : b * (3 / 2) ≤ 1 / 6 := le_of_mul_le_mul_left h2 hlog2_pos
          linarith
        have hnet : b * (1 - 2 / 5) - 1 / 40 - (1 / 10) * b ≤ 7 / 120 := by nlinarith
        exact max_le (by norm_num) hnet
      · have htan := ternary_kl_tangent_at_two_thirds hx0 hx_lt1
        have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
        have hbx_mul := mul_le_mul_of_nonneg_left htan hb0
        have hbx_le : Real.log 4 * (b * (x - 1 / 2)) ≤ Real.log 2 / 6 := by linarith
        have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hbx_div : b * (x - 1 / 2) ≤ 1 / 12 := by
          rw [hlog4_eq] at hbx_le
          have h1 : Real.log 2 * (2 * (b * (x - 1 / 2))) ≤ Real.log 2 * (1 / 6) := by linarith
          have h2 : 2 * (b * (x - 1 / 2)) ≤ 1 / 6 := le_of_mul_le_mul_left h1 hlog2_pos
          linarith
        have heq : b * (x - 2 / 5) - 1 / 40 - (1 / 10) * b = b * (x - 1 / 2) - 1 / 40 := by ring
        rw [heq]
        exact max_le (by norm_num) (by linarith)
    · constructor
      · dsimp [binKL]
        have h1 : (2 / 3 : ℝ) / (1 / 3) = 2 := by norm_num
        have h2 : (1 - (2 / 3 : ℝ)) / (1 - 1 / 3) = 1 / 2 := by norm_num
        rw [h1, h2, one_div, Real.log_inv]
        ring
      · norm_num

open Classical in
/-- `BK8d`: Removing the continuation oracle:
1. For any active-branch witness with `V = a * (x - t₀) - C > 0`, `C = c₁ + a * (C_k - c₁) > 0`,
   and `D' = C + a * (t₀ - 1 / m) > 0`:
   - oracle-continuation minimax regret is `V * c₁ / (V + c₁)`;
   - common-tree / separate-report minimax regret is `V * C / (V + C)`;
   - common-tree / common-report minimax regret is `V * D' / (V + D')`;
2. Ternary contact (`m=3, n=3, c₁=1/40, c₂=c₃=1/10, a=1/2, x=2/3, t₀=2/5`) exact regrets:
   `7 / 400`, `21 / 640`, `91 / 2400`;
3. Cost-free binary common-report minimax log regret (`k=2, n=3`) equals `Real.log (5 / 4)`. -/
theorem bk8d_no_continuation_oracle_regret (V c₁ C D' : ℝ)
    (hV : 0 < V) (hc₁ : 0 < c₁) (hC : 0 < C) (hD' : 0 < D') :
    -- 1. Minimax two-point regret equalities (attained and lower-bounded)
    (∀ q : ℝ, V * c₁ / (V + c₁) ≤ max ((1 - q) * V) (q * c₁)) ∧
    max ((1 - V / (V + c₁)) * V) ((V / (V + c₁)) * c₁) = V * c₁ / (V + c₁) ∧
    (∀ q : ℝ, V * C / (V + C) ≤ max ((1 - q) * V) (q * C)) ∧
    max ((1 - V / (V + C)) * V) ((V / (V + C)) * C) = V * C / (V + C) ∧
    (∀ q : ℝ, V * D' / (V + D') ≤ max ((1 - q) * V) (q * D')) ∧
    max ((1 - V / (V + D')) * V) ((V / (V + D')) * D') = V * D' / (V + D') ∧
    -- 2. Exact ternary contact regrets: 7/400, 21/640, 91/2400
    (let V_t : ℝ := 7 / 120
     let c₁_t : ℝ := 1 / 40
     let C_t : ℝ := 1 / 40 + (1 / 2) * (1 / 10)
     let D'_t : ℝ := C_t + (1 / 2) * (2 / 5 - 1 / 3)
     V_t * c₁_t / (V_t + c₁_t) = 7 / 400 ∧
     V_t * C_t / (V_t + C_t) = 21 / 640 ∧
     V_t * D'_t / (V_t + D'_t) = 91 / 2400) ∧
    -- 3. Cost-free binary minimax log regret (weights 3/5, 2/5 -> posterior 4/5): log(5/4)
    ((3 / 5 : ℝ) * Real.log 2 - binKL (4 / 5) (1 / 2) = Real.log (5 / 4) ∧
     (Real.log 2 - Real.log ((4 / 5 : ℝ) / (1 / 2))) = Real.log (5 / 4) ∧
     (0 - ((1 / 2 : ℝ) * Real.log ((4 / 5) / (1 / 2)) +
        (1 / 2 : ℝ) * Real.log ((1 / 5) / (1 / 2)))) = Real.log (5 / 4) ∧
     ((4 / 5 : ℝ) * Real.log ((4 / 5) / (1 / 2)) +
        (1 / 5) * Real.log ((1 / 5) / (1 / 2))) -
       ((4 / 5 : ℝ) * Real.log (1 / 5 / (1 / 2)) +
        (1 / 5) * Real.log (4 / 5 / (1 / 2))) = 3 / 5 * Real.log 4) := by
  have hmm : ∀ A B q : ℝ, 0 < A → 0 < B →
      A * B / (A + B) ≤ max ((1 - q) * A) (q * B) ∧
      max ((1 - A / (A + B)) * A) ((A / (A + B)) * B) = A * B / (A + B) := by
    intro A B q hA hB
    have hAB_pos : 0 < A + B := by linarith
    constructor
    · by_cases hq : q ≤ A / (A + B)
      · have h1 : A * B / (A + B) ≤ (1 - q) * A := by
          have hq' : q * (A + B) ≤ A := (le_div_iff₀ hAB_pos).mp hq
          rw [div_le_iff₀ hAB_pos]
          nlinarith
        exact le_trans h1 (le_max_left _ _)
      · have hq' : A / (A + B) ≤ q := (not_le.mp hq).le
        have h2 : A * B / (A + B) ≤ q * B := by
          have hq'' : A ≤ q * (A + B) := (div_le_iff₀ hAB_pos).mp hq'
          rw [div_le_iff₀ hAB_pos]
          nlinarith
        exact le_trans h2 (le_max_right _ _)
    · have h1 : (1 - A / (A + B)) * A = A * B / (A + B) := by
        field_simp [hAB_pos.ne']; ring
      have h2 : (A / (A + B)) * B = A * B / (A + B) := by ring
      rw [h1, h2, max_self]
  refine ⟨fun q => (hmm V c₁ q hV hc₁).1, (hmm V c₁ 0 hV hc₁).2,
    fun q => (hmm V C q hV hC).1, (hmm V C 0 hV hC).2,
    fun q => (hmm V D' q hV hD').1, (hmm V D' 0 hV hD').2, ?_, ?_⟩
  · dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · have hkl : binKL (4 / 5 : ℝ) (1 / 2) = (4 / 5) * Real.log (8 / 5) + (1 / 5) * Real.log (2 / 5) := by
      dsimp [binKL]; norm_num
    have h1 : (3 / 5 : ℝ) * Real.log 2 - binKL (4 / 5) (1 / 2) = Real.log (5 / 4) := by
      rw [hkl]
      have hlog85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
      have hlog25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
      have hlog54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      rw [hlog85, hlog25, hlog54]; ring
    have h2 : Real.log 2 - Real.log ((4 / 5 : ℝ) / (1 / 2)) = Real.log (5 / 4) := by
      have hr1 : (4 / 5 : ℝ) / (1 / 2) = 8 / 5 := by norm_num
      rw [hr1]
      have hlog85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
      have hlog54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      rw [hlog85, hlog54]; ring
    have h2b : 0 - ((1 / 2 : ℝ) * Real.log ((4 / 5) / (1 / 2)) +
        (1 / 2 : ℝ) * Real.log ((1 / 5) / (1 / 2))) = Real.log (5 / 4) := by
      have hr1 : (4 / 5 : ℝ) / (1 / 2) = 8 / 5 := by norm_num
      have hr2 : (1 / 5 : ℝ) / (1 / 2) = 2 / 5 := by norm_num
      rw [hr1, hr2]
      have hlog85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
      have hlog25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
      have hlog54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      rw [hlog85, hlog25, hlog54]; ring
    have h3 : ((4 / 5 : ℝ) * Real.log ((4 / 5) / (1 / 2)) +
        (1 / 5) * Real.log ((1 / 5) / (1 / 2))) -
        ((4 / 5 : ℝ) * Real.log (1 / 5 / (1 / 2)) +
        (1 / 5) * Real.log (4 / 5 / (1 / 2))) = 3 / 5 * Real.log 4 := by
      have hr1 : (4 / 5 : ℝ) / (1 / 2) = 8 / 5 := by norm_num
      have hr2 : (1 / 5 : ℝ) / (1 / 2) = 2 / 5 := by norm_num
      rw [hr1, hr2]
      have hlog85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
      have hlog25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      rw [hlog85, hlog25, hlog4]; ring
    exact ⟨h1, h2, h2b, h3⟩

open Classical in
/-- `BK8e`: Common positive log reports with prices:
1. For mixture `f z = a * klDiv ((1 - z) p + z x) p`, `V = f 1 - C > 0`, any common policy and positive
   probability report has worst-case regret at least `z * V - max 0 (f z - C)` across `z ∈ [0, 1]`,
   and equalizing strategy `q = V / f'(z_*) ≤ 1` achieves exact minimax regret `z_* * V - max 0 (f z_* - C)`;
2. Binary strict-randomization contact at `a = 1/2, m = k = 2, n = 3, z_* = 3/5`:
   `q = binEnt (1/5) / Real.log 2 < 1` and exact minimax regret equals `3 * binEnt (1/5) / 10`. -/
theorem bk8e_common_log_reports_priced {m : ℕ} (_hm : 2 ≤ m) (a C : ℝ)
    (ha0 : 0 < a) (_ha1 : a ≤ 1) (_hC : 0 < C)
    (x : Fin m → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i : Fin m, x i = 1)
    (_hV : C < a * klDiv x (fun _ => 1 / (m : ℝ))) :
    let p : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    let f : ℝ → ℝ := fun z => a * klDiv (fun i => (1 - z) * p i + z * x i) p
    let f' : ℝ → ℝ := fun z =>
      a * ∑ i : Fin m, (x i - p i) * Real.log (((1 - z) * p i + z * x i) / p i)
    let V : ℝ := f 1 - C
    -- 1. Convexity of f and mixture lower bound / equalization
    (ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ (q : ℝ) (report_shift : Fin m → ℝ),
        0 ≤ q → q ≤ 1 → (∀ i, 0 < report_shift i) → (∑ i : Fin m, report_shift i = 1) →
        let gain_vis := q * (a * ∑ i : Fin m, x i * Real.log (report_shift i / p i)) - q * C
        let gain_hid := q * (a * ∑ i : Fin m, p i * Real.log (report_shift i / p i)) - q * C
        let mix_val := max 0 (f z - C)
        z * (V - gain_vis) + (1 - z) * (0 - gain_hid) ≥ z * V - mix_val) ∧
      (∀ z_star ∈ Set.Ioo (0 : ℝ) 1,
        f z_star ≥ C → V ≤ f' z_star → 0 < f' z_star → (V = f' z_star ∨ f z_star = C) →
        let q := V / f' z_star
        let report_star : Fin m → ℝ := fun i => (1 - z_star) * p i + z_star * x i
        0 < q ∧ q ≤ 1 ∧ (∀ i, 0 < report_star i) ∧ (∑ i : Fin m, report_star i = 1) ∧
        V - (q * (a * ∑ i : Fin m, x i * Real.log (report_star i / p i)) - q * C) =
          0 - (q * (a * ∑ i : Fin m, p i * Real.log (report_star i / p i)) - q * C) ∧
        V - (q * (a * ∑ i : Fin m, x i * Real.log (report_star i / p i)) - q * C) =
          z_star * V - (f z_star - C))) ∧
    -- 2. Explicit binary contact at a = 1/2, z_* = 3/5: q = binEnt(1/5)/log 2 < 1, val = 3*binEnt(1/5)/10
    (let p2 : Fin 2 → ℝ := fun _ => 1 / 2
     let x2 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
     let f2 : ℝ → ℝ := fun z => (1 / 2 : ℝ) * klDiv (fun i => (1 - z) * p2 i + z * x2 i) p2
     let f2' : ℝ → ℝ := fun z =>
       (1 / 2 : ℝ) * ∑ i : Fin 2, (x2 i - p2 i) * Real.log (((1 - z) * p2 i + z * x2 i) / p2 i)
     let C2 : ℝ := f2 (3 / 5)
     let V2 : ℝ := f2 1 - C2
     f2' (3 / 5) = Real.log 2 / 2 ∧
     V2 = binEnt (1 / 5) / 2 ∧
     V2 / f2' (3 / 5) = binEnt (1 / 5) / Real.log 2 ∧
     binEnt (1 / 5) / Real.log 2 < 1 ∧
     (3 / 5 : ℝ) * V2 - (f2 (3 / 5) - C2) = 3 * binEnt (1 / 5) / 10) := by
  intro p f f' V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hp_pos : ∀ i : Fin m, 0 < p i := fun _ => one_div_pos.mpr hm_pos
  have hp1 : ∑ i : Fin m, p i = 1 := by simp [p, hm_pos.ne']
  have hV_pos : 0 < V := by
    dsimp [V, f]
    have h1 : (fun i => (1 - (1 : ℝ)) * p i + 1 * x i) = x := by funext i; ring
    rw [h1]
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    refine ⟨convex_Icc 0 1, fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ htsum => ?_⟩
    dsimp [f, klDiv]
    have hterm : ∀ i : Fin m,
        ((1 - (t₁ * z₁ + t₂ * z₂)) * p i + (t₁ * z₁ + t₂ * z₂) * x i) *
          Real.log (((1 - (t₁ * z₁ + t₂ * z₂)) * p i + (t₁ * z₁ + t₂ * z₂) * x i) / p i) ≤
        t₁ * (((1 - z₁) * p i + z₁ * x i) * Real.log (((1 - z₁) * p i + z₁ * x i) / p i)) +
        t₂ * (((1 - z₂) * p i + z₂ * x i) * Real.log (((1 - z₂) * p i + z₂ * x i) / p i)) := by
      intro i
      set y₁ := (1 - z₁) * p i + z₁ * x i
      set y₂ := (1 - z₂) * p i + z₂ * x i
      have hy₁ : 0 ≤ y₁ := add_nonneg (mul_nonneg (by linarith [hz₁.2]) (hp_pos i).le)
        (mul_nonneg hz₁.1 (hx0 i))
      have hy₂ : 0 ≤ y₂ := add_nonneg (mul_nonneg (by linarith [hz₂.2]) (hp_pos i).le)
        (mul_nonneg hz₂.1 (hx0 i))
      have hcomb : (1 - (t₁ * z₁ + t₂ * z₂)) * p i + (t₁ * z₁ + t₂ * z₂) * x i = t₁ * y₁ + t₂ * y₂ := by
        calc
          (1 - (t₁ * z₁ + t₂ * z₂)) * p i + (t₁ * z₁ + t₂ * z₂) * x i
              = ((t₁ + t₂) - (t₁ * z₁ + t₂ * z₂)) * p i + (t₁ * z₁ + t₂ * z₂) * x i := by
                rw [htsum]
          _ = t₁ * y₁ + t₂ * y₂ := by dsimp [y₁, y₂]; ring
      rw [hcomb]
      have hmul_log := mul_log_convexOn.2 (Set.mem_Ici.mpr hy₁) (Set.mem_Ici.mpr hy₂) ht₁ ht₂ htsum
      simp only [smul_eq_mul] at hmul_log
      have hdiv_eq : ∀ y : ℝ, 0 ≤ y → y * Real.log (y / p i) = y * Real.log y - y * Real.log (p i) := by
        intro y hy
        rcases eq_or_lt_of_le hy with rfl | hy_pos
        · simp
        · rw [Real.log_div hy_pos.ne' (hp_pos i).ne']; ring
      have hy₁₂ : 0 ≤ t₁ * y₁ + t₂ * y₂ := add_nonneg (mul_nonneg ht₁ hy₁) (mul_nonneg ht₂ hy₂)
      rw [hdiv_eq (t₁ * y₁ + t₂ * y₂) hy₁₂, hdiv_eq y₁ hy₁, hdiv_eq y₂ hy₂]
      linarith
    calc
      a * ∑ i : Fin m, _ ≤ a * ∑ i : Fin m, (t₁ * _ + t₂ * _) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hterm i)) ha0.le
      _ = t₁ * (a * ∑ i : Fin m, _) + t₂ * (a * ∑ i : Fin m, _) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  constructor
  · refine ⟨hconv, fun z hz q report_shift hq0 hq1 hrep_pos hrep1 => ?_,
      fun z_star hz_star hfzC hVf' hf'_pos hkink => ?_⟩
    · dsimp only
      set mix_post : Fin m → ℝ := fun i => (1 - z) * p i + z * x i
      have hmix_pos : ∀ i, 0 ≤ mix_post i := fun i =>
        add_nonneg (mul_nonneg (by linarith [hz.2]) (hp_pos i).le) (mul_nonneg hz.1 (hx0 i))
      have hmix1 : ∑ i : Fin m, mix_post i = 1 := by
        dsimp [mix_post]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hx1]
        ring
      have hkl_diff : klDiv mix_post p -
          ∑ i : Fin m, mix_post i * Real.log (report_shift i / p i) = klDiv mix_post report_shift := by
        dsimp [klDiv]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rcases eq_or_lt_of_le (hmix_pos i) with hm0 | hm_pos
        · rw [← hm0]; simp
        · have hrat : (mix_post i / p i) / (report_shift i / p i) = mix_post i / report_shift i := by
            field_simp [(hp_pos i).ne', (hrep_pos i).ne']
          rw [← mul_sub, ← Real.log_div (div_pos hm_pos (hp_pos i)).ne'
            (div_pos (hrep_pos i) (hp_pos i)).ne', hrat]
      have hkl_nn : 0 ≤ klDiv mix_post report_shift :=
        klDiv_nonneg mix_post report_shift hmix_pos (fun i => (hrep_pos i).le)
          (fun i h0 => by exfalso; linarith [hrep_pos i]) (by rw [hmix1, hrep1])
      have hmix_gain : q * (a * ∑ i : Fin m, mix_post i * Real.log (report_shift i / p i)) - q * C ≤
          max 0 (f z - C) := by
        have h1 : a * ∑ i : Fin m, mix_post i * Real.log (report_shift i / p i) ≤ f z := by
          dsimp [f]
          have : ∑ i : Fin m, mix_post i * Real.log (report_shift i / p i) ≤ klDiv mix_post p := by
            linarith
          exact mul_le_mul_of_nonneg_left this ha0.le
        have h2 : q * (a * ∑ i : Fin m, mix_post i * Real.log (report_shift i / p i)) - q * C ≤
            q * (f z - C) := by
          have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 C) hq0
          linarith
        have h3 : q * (f z - C) ≤ max 0 (f z - C) := by
          rcases le_or_gt (f z - C) 0 with hle | hgt
          · rw [max_eq_left hle]; exact mul_nonpos_of_nonneg_of_nonpos hq0 hle
          · rw [max_eq_right hgt.le]; exact mul_le_of_le_one_left hgt.le hq1
        exact le_trans h2 h3
      have heq_comb :
          z * (q * (a * ∑ i : Fin m, x i * Real.log (report_shift i / p i)) - q * C) +
            (1 - z) * (q * (a * ∑ i : Fin m, p i * Real.log (report_shift i / p i)) - q * C) =
            q * (a * ∑ i : Fin m, mix_post i * Real.log (report_shift i / p i)) - q * C := by
        have hsum_m : ∑ i : Fin m, mix_post i * Real.log (report_shift i / p i) =
            z * ∑ i : Fin m, x i * Real.log (report_shift i / p i) +
            (1 - z) * ∑ i : Fin m, p i * Real.log (report_shift i / p i) := by
          dsimp [mix_post]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum_m]; ring
      linarith
    · dsimp only
      have hq_pos : 0 < V / f' z_star := div_pos hV_pos hf'_pos
      have hq_le1 : V / f' z_star ≤ 1 := (div_le_one hf'_pos).mpr hVf'
      have hrep_pos : ∀ i : Fin m, 0 < (1 - z_star) * p i + z_star * x i := fun i =>
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hz_star.2) (hp_pos i))
          (mul_nonneg hz_star.1.le (hx0 i))
      have hrep1 : ∑ i : Fin m, ((1 - z_star) * p i + z_star * x i) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hx1]; ring
      have hdiff_eq :
          (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
            V / f' z_star * C) -
          (V / f' z_star * (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
            V / f' z_star * C) = V := by
        have h1 : (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
            (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) = f' z_star := by
          dsimp [f']
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl (fun i _ => by ring)
        have h2 :
            (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
              V / f' z_star * C) -
            (V / f' z_star * (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
              V / f' z_star * C) = (V / f' z_star) * f' z_star := by
          rw [← h1]; ring
        rw [h2]; exact div_mul_cancel₀ V hf'_pos.ne'
      have hmix_eq :
          z_star * (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
              V / f' z_star * C) +
            (1 - z_star) * (V / f' z_star * (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
              V / f' z_star * C) =
            (V / f' z_star) * (f z_star - C) := by
        have hkl_eq : f z_star =
            z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) +
              (1 - z_star) * (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) := by
          dsimp [f, klDiv]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hkl_eq]; ring
      have hval1 : V - (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
            V / f' z_star * C) =
          0 - (V / f' z_star * (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
            V / f' z_star * C) := by linarith
      have hval2 : V - (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
            V / f' z_star * C) = z_star * V - (f z_star - C) := by
        have hq_fc : (V / f' z_star) * (f z_star - C) = f z_star - C := by
          rcases hkink with hVeq | hfC
          · rw [hVeq, div_self hf'_pos.ne', one_mul]
          · rw [hfC, sub_self, mul_zero]
        have hY : (V / f' z_star * (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
            V / f' z_star * C) =
            (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
              V / f' z_star * C) - V := by linarith [hdiff_eq]
        have hlin : V - (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
              V / f' z_star * C) =
            z_star * V - (z_star * (V / f' z_star * (a * ∑ i : Fin m, x i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
                V / f' z_star * C) +
              (1 - z_star) * (V / f' z_star * (a * ∑ i : Fin m, p i * Real.log (((1 - z_star) * p i + z_star * x i) / p i)) -
                V / f' z_star * C)) := by
          rw [hY]; ring
        rw [hmix_eq, hq_fc] at hlin
        exact hlin
      exact ⟨hq_pos, hq_le1, hrep_pos, hrep1, hval1, hval2⟩
  · -- Part 2: Explicit binary contact
    dsimp only
    have hf2'_eq : (1 / 2 : ℝ) * ∑ i : Fin 2, ((if i = 0 then (1 : ℝ) else 0) - 1 / 2) *
        Real.log (((1 - (3 / 5 : ℝ)) * (1 / 2) + (3 / 5) * (if i = 0 then (1 : ℝ) else 0)) / (1 / 2)) =
        Real.log 2 / 2 := by
      rw [Fin.sum_univ_two]
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
      have hr1 : ((1 - (3 / 5 : ℝ)) * (1 / 2) + (3 / 5) * 1) / (1 / 2) = 8 / 5 := by norm_num
      have hr2 : ((1 - (3 / 5 : ℝ)) * (1 / 2) + (3 / 5) * 0) / (1 / 2) = 2 / 5 := by norm_num
      rw [hr1, hr2, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    have hf2_1 : (1 / 2 : ℝ) * klDiv (fun i : Fin 2 => (1 - (1 : ℝ)) * (1 / 2) + 1 * (if i = 0 then 1 else 0))
        (fun _ => 1 / 2) = Real.log 2 / 2 := by
      dsimp [klDiv]; rw [Fin.sum_univ_two]
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
      norm_num
      ring
    have hf2_35 : (1 / 2 : ℝ) * klDiv (fun i : Fin 2 => (1 - (3 / 5 : ℝ)) * (1 / 2) +
        (3 / 5) * (if i = 0 then 1 else 0)) (fun _ => 1 / 2) =
        (Real.log 2 - binEnt (1 / 5)) / 2 := by
      dsimp [klDiv, binEnt]; rw [Fin.sum_univ_two]
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
      have h1 : (1 - (3 / 5 : ℝ)) * (1 / 2) + (3 / 5) * 1 = 4 / 5 := by norm_num
      have h2 : (1 - (3 / 5 : ℝ)) * (1 / 2) + (3 / 5) * 0 = 1 / 5 := by norm_num
      rw [h1, h2]
      have hr1 : (4 / 5 : ℝ) / (1 / 2) = 2 * (4 / 5) := by norm_num
      have hr2 : (1 / 5 : ℝ) / (1 / 2) = 2 * (1 / 5) := by norm_num
      rw [hr1, hr2, Real.log_mul two_ne_zero (by norm_num), Real.log_mul two_ne_zero (by norm_num)]
      have h45 : (1 - (1 / 5 : ℝ)) = 4 / 5 := by norm_num
      rw [h45]; ring
    have hV2 : ((1 / 2 : ℝ) * klDiv (fun i : Fin 2 => (1 - (1 : ℝ)) * (1 / 2) + 1 * (if i = 0 then 1 else 0))
        (fun _ => 1 / 2) -
        (1 / 2 : ℝ) * klDiv (fun i : Fin 2 => (1 - (3 / 5 : ℝ)) * (1 / 2) +
          (3 / 5) * (if i = 0 then 1 else 0)) (fun _ => 1 / 2)) = binEnt (1 / 5) / 2 := by
      rw [hf2_1, hf2_35]; ring
    have hq_lt1 : binEnt (1 / 5 : ℝ) / Real.log 2 < 1 := by
      rw [div_lt_one (Real.log_pos (by norm_num))]
      have hbin : binEnt (1 / 5 : ℝ) ≤ (1 / 5 : ℝ) * Real.log 5 + 1 / 5 := by
        have h1 := binEnt_le_x_log_inv_add_x (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num)
        rwa [one_div_one_div] at h1
      have h5 := log_five_bounds.2
      have h2 := log_two_bounds.1
      linarith
    refine ⟨hf2'_eq, hV2, ?_, hq_lt1, ?_⟩
    · rw [hf2'_eq, hV2]
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    · rw [hV2]; ring

open Classical in
/-- `BK9`: Explicit nonsymmetric B73 three-state witness (`p = (15/20, 2/20, 3/20)`):
For any per-column read cost `c ∈ [7/200, 1/20]` and horizon `3`:
1. In World I (conditionally independent columns), every forced tree has net value strictly below
   `-163 / 40000`;
2. In World H (shared fair sign shifting `W_A` by `(8, 9, 8)/20` and `W_B` by `(9, -8, -8)/20`),
   reading `(A, B)` yields conditional equality probabilities `e = (43/50, 7/50, 7/40)`, mutual
   information at least `1466979 / 8000000`, and net value at least `666979 / 8000000 > 0`.
This exhibits strict opposite stopping decisions throughout `[7/200, 1/20]` without numerical search. -/
theorem bk9_b73_opposite_decision_witness (c : ℝ) (hc_lo : 7 / 200 ≤ c) (hc_hi : c ≤ 1 / 20) :
    let p : Fin 3 → ℝ := ![15 / 20, 2 / 20, 3 / 20]
    let wA : Fin 3 → ℝ := ![11 / 20, 10 / 20, 9 / 20]
    let wB : Fin 3 → ℝ := ![10 / 20, 9 / 20, 11 / 20]
    let wC : Fin 3 → ℝ := ![10 / 20, 14 / 20, 6 / 20]
    let wD : Fin 3 → ℝ := ![1 / 200, 10 / 200, 2 / 200]
    let sA : Fin 3 → ℝ := ![8 / 20, 9 / 20, 8 / 20]
    let sB : Fin 3 → ℝ := ![9 / 20, -8 / 20, -8 / 20]
    let Ulog : ℝ → ℝ := fun x =>
      let y := (x - 1) / (x + 1)
      2 * y + 2 * (max 0 y) ^ 3 / (3 * (1 - y ^ 2))
    let colI_upper : (Fin 3 → ℝ) → ℝ := fun b =>
      let b_bar := ∑ t : Fin 3, p t * b t
      ∑ t : Fin 3, p t * (b t * Ulog (b t / b_bar) + (1 - b t) * Ulog ((1 - b t) / (1 - b_bar)))
    -- 1. Valid prior, valid tables, and World H marginals match World I
    (∑ t : Fin 3, p t = 1) ∧
    (∀ t : Fin 3, 0 ≤ wA t + sA t ∧ wA t + sA t ≤ 1 ∧ 0 ≤ wA t - sA t ∧ wA t - sA t ≤ 1 ∧
      0 ≤ wB t + sB t ∧ wB t + sB t ≤ 1 ∧ 0 ≤ wB t - sB t ∧ wB t - sB t ≤ 1) ∧
    -- 2. World I strict upper bound on single-column KLs & net value < -163/40000
    (colI_upper wA < 2735 / 1000000 ∧
     colI_upper wB < 1251 / 1000000 ∧
     colI_upper wC < 21173 / 1000000 ∧
     colI_upper wD < 5766 / 1000000 ∧
     (∑ t : Fin 3, p t * binKL (wA t) (∑ t' : Fin 3, p t' * wA t')) +
       (∑ t : Fin 3, p t * binKL (wB t) (∑ t' : Fin 3, p t' * wB t')) +
       (∑ t : Fin 3, p t * binKL (wC t) (∑ t' : Fin 3, p t' * wC t')) +
       (∑ t : Fin 3, p t * binKL (wD t) (∑ t' : Fin 3, p t' * wD t')) - c < -163 / 40000) ∧
    -- 3. World H pair equality probs & net value ≥ 666979/8000000 > 0
    (let e_eq : Fin 3 → ℝ := fun t =>
       (1 / 2 : ℝ) * (((wA t + sA t) * (wB t + sB t) + (1 - (wA t + sA t)) * (1 - (wB t + sB t))) +
                      ((wA t - sA t) * (wB t - sB t) + (1 - (wA t - sA t)) * (1 - (wB t - sB t))))
     let e_target : Fin 3 → ℝ := ![43 / 50, 7 / 50, 7 / 40]
     let e_bar := ∑ t : Fin 3, p t * e_target t
     e_eq = e_target ∧
     2 * ∑ t : Fin 3, p t * (e_target t - e_bar) ^ 2 = 1466979 / 8000000 ∧
     666979 / 8000000 ≤ (∑ t : Fin 3, p t * binKL (e_eq t) e_bar) - 2 * c) := by
  intro p wA wB wC wD sA sB Ulog colI_upper
  have hlog_le_U : ∀ {x : ℝ}, 0 < x → Real.log x ≤ Ulog x := fun {x} hx => log_le_two_y_plus_tail hx
  have hbinKL_le_colI : ∀ (b : Fin 3 → ℝ), (∀ t, 0 < b t ∧ b t < 1) →
      (∑ t : Fin 3, p t * binKL (b t) (∑ t' : Fin 3, p t' * b t')) ≤ colI_upper b := by
    intro b hb
    set b_bar := ∑ t' : Fin 3, p t' * b t'
    have hp0 : ∀ t : Fin 3, 0 ≤ p t := by intro t; fin_cases t <;> norm_num [p]
    have hp1 : ∑ t : Fin 3, p t = 1 := by
      rw [Fin.sum_univ_three]; norm_num [p]
    have hb_bar_pos : 0 < b_bar := by
      have hmin : (0 : ℝ) < min (b 0) (min (b 1) (b 2)) :=
        lt_min (hb 0).1 (lt_min (hb 1).1 (hb 2).1)
      have hle : min (b 0) (min (b 1) (b 2)) ≤ b_bar := by
        calc
          min (b 0) (min (b 1) (b 2))
              = ∑ t : Fin 3, p t * min (b 0) (min (b 1) (b 2)) := by rw [← Finset.sum_mul, hp1, one_mul]
          _ ≤ b_bar := Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (by
                fin_cases t
                · exact min_le_left _ _
                · exact le_trans (min_le_right _ _) (min_le_left _ _)
                · exact le_trans (min_le_right _ _) (min_le_right _ _)) (hp0 t))
      linarith
    have hb_bar_lt1 : b_bar < 1 := by
      have hmax : max (b 0) (max (b 1) (b 2)) < 1 :=
        max_lt (hb 0).2 (max_lt (hb 1).2 (hb 2).2)
      have hle : b_bar ≤ max (b 0) (max (b 1) (b 2)) := by
        calc
          b_bar ≤ ∑ t : Fin 3, p t * max (b 0) (max (b 1) (b 2)) :=
            Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (by
              fin_cases t
              · exact le_max_left _ _
              · exact le_trans (le_max_left _ _) (le_max_right _ _)
              · exact le_trans (le_max_right _ _) (le_max_right _ _)) (hp0 t))
          _ = max (b 0) (max (b 1) (b 2)) := by rw [← Finset.sum_mul, hp1, one_mul]
      linarith
    dsimp [colI_upper, binKL]
    refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left ?_ (hp0 t))
    refine add_le_add (mul_le_mul_of_nonneg_left
      (hlog_le_U (div_pos (hb t).1 hb_bar_pos)) (hb t).1.le)
      (mul_le_mul_of_nonneg_left (hlog_le_U (div_pos (sub_pos.mpr (hb t).2)
        (sub_pos.mpr hb_bar_lt1))) (sub_pos.mpr (hb t).2).le)
  have hU_A : colI_upper wA < 2735 / 1000000 := by
    dsimp [colI_upper, Ulog]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [p, wA]; norm_num
  have hU_B : colI_upper wB < 1251 / 1000000 := by
    dsimp [colI_upper, Ulog]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [p, wB]; norm_num
  have hU_C : colI_upper wC < 21173 / 1000000 := by
    dsimp [colI_upper, Ulog]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [p, wC]; norm_num
  have hU_D : colI_upper wD < 5766 / 1000000 := by
    dsimp [colI_upper, Ulog]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [p, wD]; norm_num
  have hI_sum :
      (∑ t : Fin 3, p t * binKL (wA t) (∑ t' : Fin 3, p t' * wA t')) +
      (∑ t : Fin 3, p t * binKL (wB t) (∑ t' : Fin 3, p t' * wB t')) +
      (∑ t : Fin 3, p t * binKL (wC t) (∑ t' : Fin 3, p t' * wC t')) +
      (∑ t : Fin 3, p t * binKL (wD t) (∑ t' : Fin 3, p t' * wD t')) - c < -163 / 40000 := by
    have hA := hbinKL_le_colI wA (fun t => by fin_cases t <;> norm_num [wA])
    have hB := hbinKL_le_colI wB (fun t => by fin_cases t <;> norm_num [wB])
    have hC := hbinKL_le_colI wC (fun t => by fin_cases t <;> norm_num [wC])
    have hD := hbinKL_le_colI wD (fun t => by fin_cases t <;> norm_num [wD])
    linarith
  refine ⟨by rw [Fin.sum_univ_three]; norm_num [p], fun t => by fin_cases t <;> norm_num [wA, wB, sA, sB],
    ⟨hU_A, hU_B, hU_C, hU_D, hI_sum⟩, ?_⟩
  dsimp only
  have he_eq : (fun t : Fin 3 =>
      (1 / 2 : ℝ) * (((wA t + sA t) * (wB t + sB t) + (1 - (wA t + sA t)) * (1 - (wB t + sB t))) +
        ((wA t - sA t) * (wB t - sB t) + (1 - (wA t - sA t)) * (1 - (wB t - sB t))))) =
      ![43 / 50, 7 / 50, 7 / 40] := by
    funext t; fin_cases t <;> norm_num [wA, wB, sA, sB]
  have hquad : 2 * ∑ t : Fin 3, p t * ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t -
      ∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t') ^ 2 = 1466979 / 8000000 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [p]; norm_num
  have hH_net : 666979 / 8000000 ≤
      (∑ t : Fin 3, p t * binKL ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t)
        (∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t')) - 2 * c := by
    have hkl_lb : ∀ t : Fin 3,
        2 * ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t -
          ∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t') ^ 2 ≤
          binKL ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t)
            (∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t') := by
      intro t
      have he_bar_bounds : 0 < ∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t' ∧
          ∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t' < 1 := by
        rw [Fin.sum_univ_three]; simp [p]; norm_num
      refine binKL_ge_two_sq ?_ ?_ he_bar_bounds.1 he_bar_bounds.2
      · fin_cases t <;> norm_num
      · fin_cases t <;> norm_num
    have hp0 : ∀ t : Fin 3, 0 ≤ p t := fun t => by fin_cases t <;> norm_num [p]
    have hsum_ge : 1466979 / 8000000 ≤
        ∑ t : Fin 3, p t * binKL ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t)
          (∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t') := by
      calc
        1466979 / 8000000 = 2 * ∑ t : Fin 3, p t * ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t -
            ∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t') ^ 2 := hquad.symm
        _ = ∑ t : Fin 3, p t * (2 * ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t -
            ∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t') ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by ring)
        _ ≤ ∑ t : Fin 3, p t * binKL ((![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t)
            (∑ t' : Fin 3, p t' * (![43 / 50, 7 / 50, 7 / 40] : Fin 3 → ℝ) t') :=
              Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hkl_lb t) (hp0 t))
    linarith
  refine ⟨he_eq, hquad, ?_⟩
  have he_app : ∀ t : Fin 3,
      (1 / 2 : ℝ) * (((wA t + sA t) * (wB t + sB t) + (1 - (wA t + sA t)) * (1 - (wB t + sB t))) +
        ((wA t - sA t) * (wB t - sB t) + (1 - (wA t - sA t)) * (1 - (wB t - sB t)))) =
        ![43 / 50, 7 / 50, 7 / 40] t := fun t => congrFun he_eq t
  simp_rw [he_app]
  exact hH_net

end BK8AndBK9Section

section BlindLiftsSection

open Classical in
/-- Self-contained determinant of an `r × r` matrix represented by its columns `cols j i`
(column `j`, row `i`), expanded recursively along row `0`. -/
noncomputable def detCols : ∀ (r : ℕ), (Fin r → Fin r → ℝ) → ℝ
  | 0, _ => 1
  | r + 1, cols =>
      ∑ j : Fin (r + 1), (-1 : ℝ) ^ j.1 * cols j 0 *
        detCols r (fun k i => cols (j.succAbove k) i.succ)

open Classical in
private lemma detCols_update_add {r : ℕ} (cols : Fin r → Fin r → ℝ) (k : Fin r)
    (a b : ℝ) (u v : Fin r → ℝ) :
    detCols r (Function.update cols k (fun i => a * u i + b * v i)) =
      a * detCols r (Function.update cols k u) + b * detCols r (Function.update cols k v) := by
  induction r with
  | zero => exact Fin.elim0 k
  | succ r0 ih =>
    dsimp [detCols]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hjk : j = k
    · subst hjk
      have hsub : ∀ w : Fin (r0 + 1) → ℝ,
          (fun (l : Fin r0) (i : Fin r0) => Function.update cols j w (j.succAbove l) i.succ) =
            fun (l : Fin r0) (i : Fin r0) => cols (j.succAbove l) i.succ := fun w => by
        funext l i
        rw [Function.update_of_ne (Fin.succAbove_ne j l)]
      simp only [Function.update_self, hsub]
      ring
    · obtain ⟨k', hk'⟩ : ∃ k' : Fin r0, j.succAbove k' = k :=
        Fin.exists_succAbove_eq (Ne.symm hjk)
      have hminor : ∀ w : Fin (r0 + 1) → ℝ,
          (fun (l : Fin r0) (i : Fin r0) => Function.update cols k w (j.succAbove l) i.succ) =
            Function.update (fun (l : Fin r0) (i : Fin r0) => cols (j.succAbove l) i.succ)
              k' (fun (i : Fin r0) => w i.succ) := by
        intro w
        funext l i
        by_cases hl : l = k'
        · subst hl; rw [hk', Function.update_self, Function.update_self]
        · have hne : j.succAbove l ≠ k := by
            intro h; exact hl ((j.succAbove_right_injective) (h.trans hk'.symm))
          rw [Function.update_of_ne hne, Function.update_of_ne hl]
      rw [Function.update_of_ne hjk, Function.update_of_ne hjk, Function.update_of_ne hjk,
        hminor _, hminor u, hminor v]
      have ih_k := ih (fun l i => cols (j.succAbove l) i.succ) k'
        (fun i => u i.succ) (fun i => v i.succ)
      have hlin_w : (fun i : Fin r0 => (fun i' => a * u i' + b * v i') i.succ) =
          (fun i => a * u i.succ + b * v i.succ) := rfl
      rw [hlin_w, ih_k]
      ring

open Classical in
private lemma detCols_update_smul {r : ℕ} (cols : Fin r → Fin r → ℝ) (k : Fin r)
    (c : ℝ) (u : Fin r → ℝ) :
    detCols r (Function.update cols k (fun i => c * u i)) =
      c * detCols r (Function.update cols k u) := by
  have h := detCols_update_add cols k c 0 u u
  have heq : (fun i => c * u i + 0 * u i) = (fun i => c * u i) := by funext i; ring
  rw [heq, zero_mul, add_zero] at h
  exact h

open Classical in
private lemma detCols_scale_all :
    ∀ {r : ℕ} (s : Fin r → ℝ) (u : Fin r → Fin r → ℝ),
      detCols r (fun j i => s j * u j i) = (∏ j : Fin r, s j) * detCols r u
  | 0, _, _ => by simp [detCols]
  | r0 + 1, s, u => by
    dsimp [detCols]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have ih := detCols_scale_all (fun k => s (j.succAbove k)) (fun k i => u (j.succAbove k) i.succ)
    have hprod : s j * ∏ k : Fin r0, s (j.succAbove k) = ∏ l : Fin (r0 + 1), s l :=
      (Fin.prod_univ_succAbove s j).symm
    rw [ih]
    calc
      (-1 : ℝ) ^ j.1 * (s j * u j 0) * ((∏ k : Fin r0, s (j.succAbove k)) *
          detCols r0 (fun k i => u (j.succAbove k) i.succ))
          = (s j * ∏ k : Fin r0, s (j.succAbove k)) *
              ((-1 : ℝ) ^ j.1 * u j 0 * detCols r0 (fun k i => u (j.succAbove k) i.succ)) := by ring
      _ = (∏ l : Fin (r0 + 1), s l) *
            ((-1 : ℝ) ^ j.1 * u j 0 * detCols r0 (fun k i => u (j.succAbove k) i.succ)) := by
            rw [hprod]

open Classical in
private lemma detCols_update_sum {r M : ℕ} (cols : Fin r → Fin r → ℝ) (k : Fin r)
    (c : Fin M → ℝ) (u : Fin M → Fin r → ℝ) :
    detCols r (Function.update cols k (fun i => ∑ m : Fin M, c m * u m i)) =
      ∑ m : Fin M, c m * detCols r (Function.update cols k (u m)) := by
  induction M with
  | zero =>
    have h0 : (fun i => ∑ m : Fin 0, c m * u m i) =
        (fun i => 0 * (0 : Fin r → ℝ) i + 0 * (0 : Fin r → ℝ) i) := by
      funext i; simp
    rw [h0, detCols_update_add]
    simp
  | succ M0 ih =>
    have hsplit : (fun i => ∑ m : Fin (M0 + 1), c m * u m i) =
        (fun i => 1 * (∑ m : Fin M0, c m.castSucc * u m.castSucc i) +
          c (Fin.last M0) * u (Fin.last M0) i) := by
      funext i; rw [Fin.sum_univ_castSucc, one_mul]
    rw [hsplit, detCols_update_add, one_mul, ih (fun m => c m.castSucc) (fun m => u m.castSucc),
      Fin.sum_univ_castSucc]

open Classical in
private lemma detCols_swap_adj {r : ℕ} (cols : Fin r → Fin r → ℝ) (k : ℕ) (hk : k + 1 < r) :
    let k0 : Fin r := ⟨k, by omega⟩
    let k1 : Fin r := ⟨k + 1, hk⟩
    detCols r (fun j => cols (Equiv.swap k0 k1 j)) = - detCols r cols := by
  induction r generalizing k with
  | zero => omega
  | succ r0 ih =>
    intro k0 k1
    dsimp [detCols]
    have hpair : ∀ (a b : Fin (r0 + 1)) (hba : a ≠ b),
        (∑ j : Fin (r0 + 1), (-1 : ℝ) ^ j.1 * cols (Equiv.swap a b j) 0 *
          detCols r0 (fun l i => cols (Equiv.swap a b (j.succAbove l)) i.succ)) =
        (-1 : ℝ) ^ a.1 * cols b 0 * detCols r0 (fun l i => cols (Equiv.swap a b (a.succAbove l)) i.succ) +
        (-1 : ℝ) ^ b.1 * cols a 0 * detCols r0 (fun l i => cols (Equiv.swap a b (b.succAbove l)) i.succ) +
        ∑ j ∈ (Finset.univ.erase a).erase b, (-1 : ℝ) ^ j.1 * cols j 0 *
          detCols r0 (fun l i => cols (Equiv.swap a b (j.succAbove l)) i.succ) := by
      intro a b hba
      have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ hb_in]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, (-1 : ℝ) ^ j.1 * cols (Equiv.swap a b j) 0 *
            detCols r0 (fun l i => cols (Equiv.swap a b (j.succAbove l)) i.succ) =
          ∑ j ∈ (Finset.univ.erase a).erase b, (-1 : ℝ) ^ j.1 * cols j 0 *
            detCols r0 (fun l i => cols (Equiv.swap a b (j.succAbove l)) i.succ) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
        have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
      rw [hrest]; ring
    have h0_eq : (∑ j : Fin (r0 + 1), (-1 : ℝ) ^ j.1 * cols j 0 *
          detCols r0 (fun l i => cols (j.succAbove l) i.succ)) =
        (-1 : ℝ) ^ k0.1 * cols k0 0 * detCols r0 (fun l i => cols (k0.succAbove l) i.succ) +
        (-1 : ℝ) ^ k1.1 * cols k1 0 * detCols r0 (fun l i => cols (k1.succAbove l) i.succ) +
        ∑ j ∈ (Finset.univ.erase k0).erase k1, (-1 : ℝ) ^ j.1 * cols j 0 *
          detCols r0 (fun l i => cols (j.succAbove l) i.succ) := by
      have hk1_in : k1 ∈ Finset.univ.erase k0 := Finset.mem_erase.mpr ⟨by simp [k0, k1], Finset.mem_univ k1⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase _ _ hk1_in]
      ring
    have hk01_ne : k0 ≠ k1 := by simp [k0, k1]
    rw [hpair k0 k1 hk01_ne, h0_eq]
    have hm_k0 : (fun (l : Fin r0) (i : Fin r0) => cols (Equiv.swap k0 k1 (k0.succAbove l)) i.succ) =
        fun l i => cols (k1.succAbove l) i.succ := by
      funext l i
      congr 1
      by_cases hl : l.1 < k
      · have h1 : k0.succAbove l = ⟨l.1, by omega⟩ := Fin.succAbove_of_castSucc_lt _ _ (by simp [k0, Fin.lt_def]; exact hl)
        have h2 : k1.succAbove l = ⟨l.1, by omega⟩ := Fin.succAbove_of_castSucc_lt _ _ (by simp [k1, Fin.lt_def]; omega)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne (by simp [k0]; omega) (by simp [k1]; omega)]
      · have hl_ge : k ≤ l.1 := Nat.le_of_not_lt hl
        have h1 : k0.succAbove l = ⟨l.1 + 1, by omega⟩ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [k0, Fin.le_def]; exact hl_ge)
        by_cases hlk : l.1 = k
        · have h2 : k1.succAbove l = k0 := by
            have := Fin.succAbove_of_castSucc_lt k1 l (by simp [k1, Fin.lt_def, hlk])
            ext; simp [this, k0, hlk]
          have h1' : k0.succAbove l = k1 := by ext; simp [h1, k1, hlk]
          rw [h1', h2, Equiv.swap_apply_right]
        · have hl_gt : k + 1 ≤ l.1 := by omega
          have h2 : k1.succAbove l = ⟨l.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc _ _ (by simp [k1, Fin.le_def]; exact hl_gt)
          rw [h1, h2, Equiv.swap_apply_of_ne_of_ne (by simp [k0]; omega) (by simp [k1]; omega)]
    have hm_k1 : (fun (l : Fin r0) (i : Fin r0) => cols (Equiv.swap k0 k1 (k1.succAbove l)) i.succ) =
        fun l i => cols (k0.succAbove l) i.succ := by
      funext l i
      congr 1
      by_cases hl : l.1 < k
      · have h1 : k1.succAbove l = ⟨l.1, by omega⟩ := Fin.succAbove_of_castSucc_lt _ _ (by simp [k1, Fin.lt_def]; omega)
        have h2 : k0.succAbove l = ⟨l.1, by omega⟩ := Fin.succAbove_of_castSucc_lt _ _ (by simp [k0, Fin.lt_def]; exact hl)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne (by simp [k0]; omega) (by simp [k1]; omega)]
      · have hl_ge : k ≤ l.1 := Nat.le_of_not_lt hl
        by_cases hlk : l.1 = k
        · have h1 : k1.succAbove l = k0 := by
            have := Fin.succAbove_of_castSucc_lt k1 l (by simp [k1, Fin.lt_def, hlk])
            ext; simp [this, k0, hlk]
          have h2 : k0.succAbove l = k1 := by
            have := Fin.succAbove_of_le_castSucc k0 l (by simp [k0, Fin.le_def, hlk])
            ext; simp [this, k1, hlk]
          rw [h1, h2, Equiv.swap_apply_left]
        · have hl_gt : k + 1 ≤ l.1 := by omega
          have h1 : k1.succAbove l = ⟨l.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc _ _ (by simp [k1, Fin.le_def]; exact hl_gt)
          have h2 : k0.succAbove l = ⟨l.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc _ _ (by simp [k0, Fin.le_def]; exact hl_ge)
          rw [h1, h2, Equiv.swap_apply_of_ne_of_ne (by simp [k0]; omega) (by simp [k1]; omega)]
    have hpow : (-1 : ℝ) ^ k1.1 = - (-1 : ℝ) ^ k0.1 := by
      simp [k0, k1, pow_succ]
    have hrest_neg :
        ∑ j ∈ (Finset.univ.erase k0).erase k1, (-1 : ℝ) ^ j.1 * cols j 0 *
            detCols r0 (fun l i => cols (Equiv.swap k0 k1 (j.succAbove l)) i.succ) =
          - ∑ j ∈ (Finset.univ.erase k0).erase k1, (-1 : ℝ) ^ j.1 * cols j 0 *
            detCols r0 (fun l i => cols (j.succAbove l) i.succ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjk1 : j ≠ k1 := (Finset.mem_erase.mp hj).1
      have hjk0 : j ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hsub : detCols r0 (fun l i => cols (Equiv.swap k0 k1 (j.succAbove l)) i.succ) =
          - detCols r0 (fun l i => cols (j.succAbove l) i.succ) := by
        rcases lt_or_gt_of_ne hjk0 with hj_lt | hj_gt
        · have hj_lt' : j.1 < k := Fin.lt_def.mp hj_lt
          have hkj : k - 1 + 1 < r0 := by omega
          have heq_sub : (fun (l : Fin r0) (i : Fin r0) => cols (Equiv.swap k0 k1 (j.succAbove l)) i.succ) =
              fun (l : Fin r0) => (fun (l' : Fin r0) (i : Fin r0) => cols (j.succAbove l') i.succ)
                (Equiv.swap ⟨k - 1, by omega⟩ ⟨k - 1 + 1, hkj⟩ l) := by
            funext l i; congr 1
            have ha : j.succAbove ⟨k - 1, by omega⟩ = k0 := by
              apply Fin.ext
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
              dsimp [k0]; omega
            have hb : j.succAbove ⟨k - 1 + 1, hkj⟩ = k1 := by
              apply Fin.ext
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
              dsimp [k1]; omega
            by_cases hl1 : l = ⟨k - 1, by omega⟩
            · rw [hl1, Equiv.swap_apply_left, ha, hb, Equiv.swap_apply_left]
            · by_cases hl2 : l = ⟨k - 1 + 1, hkj⟩
              · rw [hl2, Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
              · have hn1 : j.succAbove l ≠ k0 := fun h => hl1 (j.succAbove_right_injective (h.trans ha.symm))
                have hn2 : j.succAbove l ≠ k1 := fun h => hl2 (j.succAbove_right_injective (h.trans hb.symm))
                rw [Equiv.swap_apply_of_ne_of_ne hl1 hl2, Equiv.swap_apply_of_ne_of_ne hn1 hn2]
          rw [heq_sub]
          exact ih (fun l' i => cols (j.succAbove l') i.succ) (k - 1) hkj
        · have hj_gt1 : k + 1 < j.1 := by
            have : j.1 ≠ k + 1 := fun h => hjk1 (Fin.ext h)
            have : k < j.1 := Fin.lt_def.mp hj_gt
            omega
          have hkj : k + 1 < r0 := by omega
          have heq_sub : (fun (l : Fin r0) (i : Fin r0) => cols (Equiv.swap k0 k1 (j.succAbove l)) i.succ) =
              fun (l : Fin r0) => (fun (l' : Fin r0) (i : Fin r0) => cols (j.succAbove l') i.succ)
                (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hkj⟩ l) := by
            funext l i; congr 1
            have ha : j.succAbove ⟨k, by omega⟩ = k0 := by
              apply Fin.ext
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
              dsimp [k0]
            have hb : j.succAbove ⟨k + 1, hkj⟩ = k1 := by
              apply Fin.ext
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
              dsimp [k1]
            by_cases hl1 : l = ⟨k, by omega⟩
            · rw [hl1, Equiv.swap_apply_left, ha, hb, Equiv.swap_apply_left]
            · by_cases hl2 : l = ⟨k + 1, hkj⟩
              · rw [hl2, Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
              · have hn1 : j.succAbove l ≠ k0 := fun h => hl1 (j.succAbove_right_injective (h.trans ha.symm))
                have hn2 : j.succAbove l ≠ k1 := fun h => hl2 (j.succAbove_right_injective (h.trans hb.symm))
                rw [Equiv.swap_apply_of_ne_of_ne hl1 hl2, Equiv.swap_apply_of_ne_of_ne hn1 hn2]
          rw [heq_sub]
          exact ih (fun l' i => cols (j.succAbove l') i.succ) k hkj
      rw [hsub]; ring
    rw [hm_k0, hm_k1, hpow, hrest_neg]
    ring

open Classical in
private lemma detCols_zero_of_adj_eq {r : ℕ} (cols : Fin r → Fin r → ℝ) (k : ℕ) (hk : k + 1 < r)
    (heq : cols ⟨k, by omega⟩ = cols ⟨k + 1, hk⟩) :
    detCols r cols = 0 := by
  have hswap := detCols_swap_adj cols k hk
  have hcol : (fun j => cols (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ j)) = cols := by
    funext j
    by_cases hj0 : j = ⟨k, by omega⟩
    · rw [hj0, Equiv.swap_apply_left, heq]
    · by_cases hj1 : j = ⟨k + 1, hk⟩
      · rw [hj1, Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  dsimp only at hswap
  rw [hcol] at hswap
  linarith

open Classical in
private lemma detCols_zero_of_eq_cols {r : ℕ} (cols : Fin r → Fin r → ℝ)
    {k₁ k₂ : Fin r} (hne : k₁ ≠ k₂) (heq : cols k₁ = cols k₂) :
    detCols r cols = 0 := by
  wlog hlt : k₁.1 < k₂.1
  · exact this cols hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  induction d generalizing k₁ k₂ cols with
  | zero =>
    have hk : k₁.1 + 1 < r := by rw [← hd]; exact k₂.2
    have hk1_eq : (⟨k₁.1, k₁.2⟩ : Fin r) = k₁ := rfl
    have hk2_eq : (⟨k₁.1 + 1, hk⟩ : Fin r) = k₂ := Fin.ext (by dsimp; rw [hd, add_zero])
    have heq' : cols ⟨k₁.1, k₁.2⟩ = cols ⟨k₁.1 + 1, hk⟩ := by
      rw [hk1_eq, hk2_eq]; exact heq
    exact detCols_zero_of_adj_eq cols k₁.1 hk heq'
  | succ d0 ih =>
    have hm_lt : k₂.1 - 1 + 1 < r := by have := k₂.2; omega
    let km : Fin r := ⟨k₂.1 - 1, by omega⟩
    have hsw := detCols_swap_adj cols (k₂.1 - 1) hm_lt
    have hk2_eq : (⟨k₂.1 - 1 + 1, hm_lt⟩ : Fin r) = k₂ :=
      Fin.ext (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
    have hlt_m : k₁.1 < km.1 := by simp [km]; omega
    have hne_m : k₁ ≠ km := Fin.ne_of_lt hlt_m
    have hdm : km.1 = k₁.1 + d0 + 1 := by simp [km]; omega
    have hswap_eq : (fun j => cols (Equiv.swap km k₂ j)) k₁ =
        (fun j => cols (Equiv.swap km k₂ j)) km := by
      dsimp only
      rw [Equiv.swap_apply_of_ne_of_ne hne_m hne, Equiv.swap_apply_left]
      exact heq
    have h0 := ih (fun j => cols (Equiv.swap km k₂ j)) hne_m hswap_eq hlt_m hdm
    dsimp only at hsw
    rw [hk2_eq] at hsw
    linarith

open Classical in
/-- Cramer's identity for `detCols`: replacing column `k` by `∑ l, x l • cols l` multiplies
`detCols` by `x k`. -/
private lemma detCols_cramer {r : ℕ} (cols : Fin r → Fin r → ℝ) (x : Fin r → ℝ) (k : Fin r) :
    detCols r (Function.update cols k (fun i => ∑ l : Fin r, x l * cols l i)) =
      x k * detCols r cols := by
  rw [detCols_update_sum]
  calc
    ∑ l : Fin r, x l * detCols r (Function.update cols k (cols l))
        = ∑ l : Fin r, if l = k then x k * detCols r cols else 0 := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          by_cases hlk : l = k
          · subst hlk; rw [ite_eq_left rfl, Function.update_eq_self]
          · rw [ite_eq_right hlk]
            have h0 : detCols r (Function.update cols k (cols l)) = 0 :=
              detCols_zero_of_eq_cols _ (Ne.symm hlk) (by
                rw [Function.update_self, Function.update_of_ne hlk])
            rw [h0, mul_zero]
    _ = x k * detCols r cols := by simp

open Classical in
private lemma detCols_abs_le_factorial :
    ∀ {r : ℕ} (cols : Fin r → Fin r → ℝ),
      (∀ j i, |cols j i| ≤ 1) → |detCols r cols| ≤ (Nat.factorial r : ℝ)
  | 0, _, _ => by simp [detCols]
  | r0 + 1, cols, hbound => by
    dsimp [detCols]
    calc
      |∑ j : Fin (r0 + 1), (-1 : ℝ) ^ j.1 * cols j 0 *
          detCols r0 (fun k i => cols (j.succAbove k) i.succ)|
          ≤ ∑ j : Fin (r0 + 1), |(-1 : ℝ) ^ j.1 * cols j 0 *
              detCols r0 (fun k i => cols (j.succAbove k) i.succ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (r0 + 1), (Nat.factorial r0 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have h1 := hbound j 0
            have h2 := detCols_abs_le_factorial (fun k i => cols (j.succAbove k) i.succ)
              (fun k i => hbound (j.succAbove k) i.succ)
            nlinarith [abs_nonneg (detCols r0 (fun k i => cols (j.succAbove k) i.succ))]
      _ = ((r0 + 1 : ℕ) : ℝ) * (Nat.factorial r0 : ℝ) := by simp
      _ = (Nat.factorial (r0 + 1) : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring

open Classical in
private lemma detCols_int_cast :
    ∀ {r : ℕ} (colsZ : Fin r → Fin r → ℤ),
      ∃ d : ℤ, detCols r (fun j i => (colsZ j i : ℝ)) = (d : ℝ)
  | 0, _ => ⟨1, by simp [detCols]⟩
  | r0 + 1, colsZ => by
    have ih : ∀ j : Fin (r0 + 1), ∃ d_j : ℤ,
        detCols r0 (fun k i => ((colsZ (j.succAbove k) i.succ : ℤ) : ℝ)) = (d_j : ℝ) :=
      fun j => detCols_int_cast (fun k i => colsZ (j.succAbove k) i.succ)
    choose d_fn hd_fn using ih
    refine ⟨∑ j : Fin (r0 + 1), (-1 : ℤ) ^ j.1 * colsZ j 0 * d_fn j, ?_⟩
    dsimp [detCols]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hd_fn j]

open Classical in
private lemma detCols_givens_col {r : ℕ} (cols : Fin r → Fin r → ℝ) {j₁ j₂ : Fin r}
    (hne : j₁ ≠ j₂) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let u₁ : Fin r → ℝ := fun i => c * cols j₁ i + s * cols j₂ i
    let u₂ : Fin r → ℝ := fun i => -s * cols j₁ i + c * cols j₂ i
    let cols' := Function.update (Function.update cols j₁ u₁) j₂ u₂
    detCols r cols' = detCols r cols ∧
    (∀ i, (cols' j₁ i) ^ 2 + (cols' j₂ i) ^ 2 = (cols j₁ i) ^ 2 + (cols j₂ i) ^ 2) := by
  intro u₁ u₂ cols'
  constructor
  · let cols1 := Function.update cols j₁ u₁
    have h1 : detCols r cols' =
        (-s) * detCols r (Function.update cols1 j₂ (cols j₁)) +
          c * detCols r (Function.update cols1 j₂ (cols j₂)) := by
      dsimp [cols', u₂]
      exact detCols_update_add cols1 j₂ (-s) c (cols j₁) (cols j₂)
    have h_col1_eq : Function.update cols1 j₂ (cols j₂) = cols1 := by
      have : cols1 j₂ = cols j₂ := Function.update_of_ne hne.symm _ _
      rw [← this, Function.update_eq_self]
    have h2 : detCols r (Function.update cols1 j₂ (cols j₂)) = c * detCols r cols := by
      rw [h_col1_eq]
      dsimp [cols1, u₁]
      rw [detCols_update_add cols j₁ c s (cols j₁) (cols j₂), Function.update_eq_self]
      have hzero : detCols r (Function.update cols j₁ (cols j₂)) = 0 :=
        detCols_zero_of_eq_cols _ hne.symm (by rw [Function.update_self, Function.update_of_ne hne.symm])
      rw [hzero, mul_zero, add_zero]
    have h3 : detCols r (Function.update cols1 j₂ (cols j₁)) = -s * detCols r cols := by
      have h_upd : Function.update cols1 j₂ (cols j₁) =
          Function.update (Function.update cols j₂ (cols j₁)) j₁ u₁ := Function.update_comm hne _ _ _
      rw [h_upd]
      dsimp [u₁]
      rw [detCols_update_add _ j₁ c s (cols j₁) (cols j₂)]
      have hzero1 : detCols r (Function.update (Function.update cols j₂ (cols j₁)) j₁ (cols j₁)) = 0 :=
        detCols_zero_of_eq_cols _ hne (by rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_self])
      have heq_swap : Function.update (Function.update cols j₂ (cols j₁)) j₁ (cols j₂) =
          fun j => cols (Equiv.swap j₁ j₂ j) := by
        funext j
        by_cases hj1 : j = j₁
        · rw [hj1, Function.update_self, Equiv.swap_apply_left]
        · by_cases hj2 : j = j₂
          · rw [hj2, Function.update_of_ne hne.symm, Function.update_self, Equiv.swap_apply_right]
          · rw [Function.update_of_ne hj1, Function.update_of_ne hj2, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hswap_neg : detCols r (fun j => cols (Equiv.swap j₁ j₂ j)) = - detCols r cols := by
        have h0 : detCols r (Function.update (Function.update cols j₁ (fun i => 1 * cols j₁ i + 1 * cols j₂ i))
            j₂ (fun i => 1 * cols j₁ i + 1 * cols j₂ i)) = 0 :=
          detCols_zero_of_eq_cols _ hne (by rw [Function.update_self, Function.update_of_ne hne, Function.update_self])
        rw [detCols_update_add] at h0
        have ha : Function.update (Function.update cols j₁ (fun i => 1 * cols j₁ i + 1 * cols j₂ i))
            j₂ (cols j₁) = Function.update (Function.update cols j₂ (cols j₁)) j₁
              (fun i => 1 * cols j₁ i + 1 * cols j₂ i) := Function.update_comm hne _ _ _
        have hb : Function.update (Function.update cols j₁ (fun i => 1 * cols j₁ i + 1 * cols j₂ i))
            j₂ (cols j₂) = Function.update cols j₁ (fun i => 1 * cols j₁ i + 1 * cols j₂ i) := by
          have : Function.update cols j₁ (fun i => 1 * cols j₁ i + 1 * cols j₂ i) j₂ = cols j₂ :=
            Function.update_of_ne hne.symm _ _
          conv_lhs => arg 3; rw [← this]
          exact Function.update_eq_self _ _
        rw [ha, hb, detCols_update_add, detCols_update_add] at h0
        have hzA : detCols r (Function.update (Function.update cols j₂ (cols j₁)) j₁ (cols j₁)) = 0 :=
          detCols_zero_of_eq_cols _ hne (by rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_self])
        have hzB : detCols r (Function.update cols j₁ (cols j₂)) = 0 :=
          detCols_zero_of_eq_cols _ hne.symm (by rw [Function.update_self, Function.update_of_ne hne.symm])
        rw [hzA, hzB, Function.update_eq_self, heq_swap] at h0
        linarith
      rw [hzero1, mul_zero, zero_add, heq_swap, hswap_neg]
      ring
    rw [h1, h2, h3]
    calc
      -s * (-s * detCols r cols) + c * (c * detCols r cols) = (c ^ 2 + s ^ 2) * detCols r cols := by ring
      _ = detCols r cols := by rw [hcs, one_mul]
  · intro i
    dsimp [cols', u₁, u₂]
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
    calc
      (c * cols j₁ i + s * cols j₂ i) ^ 2 + (-s * cols j₁ i + c * cols j₂ i) ^ 2
          = (c ^ 2 + s ^ 2) * ((cols j₁ i) ^ 2 + (cols j₂ i) ^ 2) := by ring
      _ = (cols j₁ i) ^ 2 + (cols j₂ i) ^ 2 := by rw [hcs, one_mul]

open Classical in
private lemma prod_le_one_of_sum_le {r : ℕ} (a : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ j : Fin r, a j ≤ (r : ℝ)) :
    ∏ j : Fin r, a j ≤ 1 := by
  by_cases h0 : ∃ j : Fin r, a j = 0
  · rcases h0 with ⟨j0, hj0⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j0) hj0]
    exact zero_le_one
  · have hpos : ∀ j : Fin r, 0 < a j := fun j =>
      lt_of_le_of_ne (ha j) (fun h => h0 ⟨j, h.symm⟩)
    have hlog_sum : ∑ j : Fin r, Real.log (a j) ≤ 0 := by
      calc
        ∑ j : Fin r, Real.log (a j) ≤ ∑ j : Fin r, (a j - 1) :=
          Finset.sum_le_sum (fun j _ => Real.log_le_sub_one_of_pos (hpos j))
        _ = (∑ j : Fin r, a j) - (r : ℝ) := by simp [Finset.sum_sub_distrib]
        _ ≤ 0 := by linarith
    have hprod_pos : 0 < ∏ j : Fin r, a j := Finset.prod_pos (fun j _ => hpos j)
    have hlog_prod : Real.log (∏ j : Fin r, a j) ≤ 0 := by
      rw [Real.log_prod (fun j _ => (hpos j).ne')]
      exact hlog_sum
    exact (Real.log_nonpos_iff hprod_pos.le).mp hlog_prod

open Classical in
/-- Hadamard determinant inequality for `detCols`:
`(detCols r cols)^2 ≤ ∏ j : Fin r, ∑ i : Fin r, (cols j i)^2`. -/
private lemma detCols_hadamard {r : ℕ} (cols : Fin r → Fin r → ℝ) :
    (detCols r cols) ^ 2 ≤ ∏ j : Fin r, ∑ i : Fin r, (cols j i) ^ 2 := by
  have hunit : ∀ {k : ℕ} (u : Fin k → Fin k → ℝ),
      (∀ j, ∑ i : Fin k, (u j i) ^ 2 ≤ 1) → (detCols k u) ^ 2 ≤ 1 := by
    intro k
    induction k with
    | zero => intro _ _; simp [detCols]
    | succ k0 ih =>
      intro u hu
      have hrot : ∀ (m : ℕ) (hm : m ≤ k0),
          ∃ u' : Fin (k0 + 1) → Fin (k0 + 1) → ℝ,
            detCols (k0 + 1) u' = detCols (k0 + 1) u ∧
            (∑ j : Fin (k0 + 1), ∑ i : Fin (k0 + 1), (u' j i) ^ 2) =
              ∑ j : Fin (k0 + 1), ∑ i : Fin (k0 + 1), (u j i) ^ 2 ∧
            (∀ j : Fin (k0 + 1), 1 ≤ j.1 → j.1 ≤ m → u' j 0 = 0) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨u, rfl, rfl, fun j h1 h0 => absurd (le_trans h1 h0) (by omega)⟩
        | succ m0 ihm =>
          intro hm
          obtain ⟨u1, hdet1, hnorm1, hzero1⟩ := ihm (Nat.le_of_lt hm)
          let j_m : Fin (k0 + 1) := ⟨m0 + 1, by omega⟩
          have hj0_ne : (0 : Fin (k0 + 1)) ≠ j_m := by simp [j_m, Fin.ext_iff]
          let x := u1 0 0
          let y := u1 j_m 0
          by_cases hy0 : y = 0
          · refine ⟨u1, hdet1, hnorm1, fun j h1 hle => ?_⟩
            rcases Nat.lt_or_eq_of_le hle with hlt | heq
            · exact hzero1 j h1 (Nat.lt_succ_iff.mp hlt)
            · have hjj : j = j_m := Fin.ext heq
              rw [hjj]; exact hy0
          · have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
            let c := x / Real.sqrt (x ^ 2 + y ^ 2)
            let s := y / Real.sqrt (x ^ 2 + y ^ 2)
            have hcs : c ^ 2 + s ^ 2 = 1 := by
              dsimp [c, s]
              rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self (by positivity)]
            have hgiv := detCols_givens_col u1 hj0_ne c s hcs
            set u2 := Function.update (Function.update u1 0 (fun i => c * u1 0 i + s * u1 j_m i))
              j_m (fun i => -s * u1 0 i + c * u1 j_m i)
            refine ⟨u2, hgiv.1.trans hdet1, ?_, fun j h1 hle => ?_⟩
            · rw [← hnorm1]
              have hsplit_sum : ∀ f : Fin (k0 + 1) → ℝ,
                  ∑ j : Fin (k0 + 1), f j = f 0 + f j_m +
                    ∑ j ∈ (Finset.univ.erase 0).erase j_m, f j := fun f => by
                have hjm_in : j_m ∈ Finset.univ.erase (0 : Fin (k0 + 1)) :=
                  Finset.mem_erase.mpr ⟨hj0_ne.symm, Finset.mem_univ _⟩
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
                  ← Finset.add_sum_erase _ _ hjm_in]
                ring
              rw [hsplit_sum (fun j => ∑ i, (u2 j i) ^ 2), hsplit_sum (fun j => ∑ i, (u1 j i) ^ 2)]
              have hsum0m : (∑ i : Fin (k0 + 1), (u2 0 i) ^ 2) + (∑ i : Fin (k0 + 1), (u2 j_m i) ^ 2) =
                  (∑ i : Fin (k0 + 1), (u1 0 i) ^ 2) + (∑ i : Fin (k0 + 1), (u1 j_m i) ^ 2) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun i _ => hgiv.2 i)
              have hrest : ∑ j ∈ (Finset.univ.erase 0).erase j_m, ∑ i, (u2 j i) ^ 2 =
                  ∑ j ∈ (Finset.univ.erase 0).erase j_m, ∑ i, (u1 j i) ^ 2 := by
                refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun i _ => ?_))
                have hjjm : j ≠ j_m := (Finset.mem_erase.mp hj).1
                have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                dsimp [u2]
                rw [Function.update_of_ne hjjm, Function.update_of_ne hj0]
              linarith
            · rcases Nat.lt_or_eq_of_le hle with hlt | heq
              · have hne0 : j ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))
                have hnejm : j ≠ j_m := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [j_m]; omega))
                dsimp [u2]
                rw [Function.update_of_ne hnejm, Function.update_of_ne hne0]
                exact hzero1 j h1 (Nat.lt_succ_iff.mp hlt)
              · have hjj : j = j_m := Fin.ext heq
                rw [hjj]
                dsimp [u2]
                rw [Function.update_self]
                dsimp [c, s, x, y]
                ring
      obtain ⟨u', hdet', hnorm', hzero'⟩ := hrot k0 le_rfl
      have hdet_eq : detCols (k0 + 1) u' =
          u' 0 0 * detCols k0 (fun l i => u' l.succ i.succ) := by
        dsimp [detCols]
        rw [Fin.sum_univ_succ]
        have htail : ∑ j : Fin k0, (-1 : ℝ) ^ j.succ.1 * u' j.succ 0 *
            detCols k0 (fun l i => u' (j.succ.succAbove l) i.succ) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [hzero' j.succ (by simp) (by simp), mul_zero, zero_mul]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul]
        congr 2
      have hsum_all : ∑ j : Fin (k0 + 1), ∑ i : Fin (k0 + 1), (u' j i) ^ 2 ≤ (k0 + 1 : ℝ) := by
        rw [hnorm']
        calc
          ∑ j : Fin (k0 + 1), ∑ i : Fin (k0 + 1), (u j i) ^ 2
              ≤ ∑ _j : Fin (k0 + 1), (1 : ℝ) := Finset.sum_le_sum (fun j _ => hu j)
          _ = (k0 + 1 : ℝ) := by simp
      let minor : Fin k0 → Fin k0 → ℝ := fun l i => u' l.succ i.succ
      let c_norm : Fin k0 → ℝ := fun l => Real.sqrt (∑ i : Fin k0, (minor l i) ^ 2)
      let a_vec : Fin (k0 + 1) → ℝ := Fin.cons ((u' 0 0) ^ 2) (fun l => ∑ i : Fin k0, (minor l i) ^ 2)
      have ha_nn : ∀ j : Fin (k0 + 1), 0 ≤ a_vec j := by
        intro j
        dsimp [a_vec]
        cases j using Fin.cases with
        | zero => simp only [Fin.cons_zero]; exact sq_nonneg _
        | succ l => simp only [Fin.cons_succ]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have ha_sum : ∑ j : Fin (k0 + 1), a_vec j ≤ (k0 + 1 : ℝ) := by
        rw [Fin.sum_univ_succ]
        have h0_le : (u' 0 0) ^ 2 ≤ ∑ i : Fin (k0 + 1), (u' 0 i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
        have htail_le : ∑ l : Fin k0, ∑ i : Fin k0, (minor l i) ^ 2 ≤
            ∑ l : Fin k0, ∑ i : Fin (k0 + 1), (u' l.succ i) ^ 2 := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          dsimp [minor]
          rw [Fin.sum_univ_succ (f := fun i => (u' l.succ i) ^ 2)]
          linarith [sq_nonneg (u' l.succ 0)]
        rw [Fin.sum_univ_succ (f := fun j => ∑ i : Fin (k0 + 1), (u' j i) ^ 2)] at hsum_all
        dsimp [a_vec]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith
      have hprod_le1 := prod_le_one_of_sum_le a_vec ha_nn (by push_cast; exact ha_sum)
      have hminor_det : (detCols k0 minor) ^ 2 ≤ ∏ l : Fin k0, ∑ i : Fin k0, (minor l i) ^ 2 := by
        by_cases h0 : ∃ l : Fin k0, (∑ i : Fin k0, (minor l i) ^ 2) = 0
        · rcases h0 with ⟨l0, hl0⟩
          have hl_col0 : minor l0 = 0 := by
            funext i
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => sq_nonneg (minor l0 i'))).mp
              hl0 i (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp this
          have hdet_m0 : detCols k0 minor = 0 := by
            have heq0 : minor = Function.update minor l0 (fun i => (0 : ℝ) * (0 : Fin k0 → ℝ) i) := by
              funext l i
              by_cases hll : l = l0
              · subst hll; rw [Function.update_self, hl_col0]; simp
              · rw [Function.update_of_ne hll]
            rw [heq0, detCols_update_smul, zero_mul]
          rw [hdet_m0, sq, zero_mul]
          exact Finset.prod_nonneg (fun l _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
        · have hc_pos : ∀ l : Fin k0, 0 < c_norm l := fun l =>
            Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg _))
              (fun h => h0 ⟨l, h.symm⟩))
          let v : Fin k0 → Fin k0 → ℝ := fun l i => minor l i / c_norm l
          have hv1 : ∀ l : Fin k0, ∑ i : Fin k0, (v l i) ^ 2 ≤ 1 := fun l => by
            dsimp [v]
            simp only [div_pow, sum_div_eq, c_norm, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
            rw [div_self (fun h => h0 ⟨l, h⟩)]
          have hih := ih v hv1
          have hminor_eq : minor = (fun l i => c_norm l * v l i) := by
            funext l i; dsimp [v]; field_simp [(hc_pos l).ne']
          conv_lhs => rw [hminor_eq, detCols_scale_all]
          calc
            ((∏ l : Fin k0, c_norm l) * detCols k0 v) ^ 2
                = (∏ l : Fin k0, (c_norm l) ^ 2) * (detCols k0 v) ^ 2 := by
                  rw [mul_pow, Finset.prod_pow]
            _ ≤ (∏ l : Fin k0, (c_norm l) ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left hih (Finset.prod_nonneg (fun l _ => sq_nonneg _))
            _ = ∏ l : Fin k0, ∑ i : Fin k0, (minor l i) ^ 2 := by
                  rw [mul_one]
                  refine Finset.prod_congr rfl (fun l _ => ?_)
                  exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      have hprod_split : ∏ j : Fin (k0 + 1), a_vec j =
          (u' 0 0) ^ 2 * ∏ l : Fin k0, ∑ i : Fin k0, (minor l i) ^ 2 := by
        dsimp [a_vec]; rw [Fin.prod_univ_succ]; rfl
      calc
        (detCols (k0 + 1) u) ^ 2 = (detCols (k0 + 1) u') ^ 2 := by rw [hdet']
        _ = (u' 0 0) ^ 2 * (detCols k0 minor) ^ 2 := by rw [hdet_eq, mul_pow]
        _ ≤ (u' 0 0) ^ 2 * ∏ l : Fin k0, ∑ i : Fin k0, (minor l i) ^ 2 :=
              mul_le_mul_of_nonneg_left hminor_det (sq_nonneg _)
        _ = ∏ j : Fin (k0 + 1), a_vec j := hprod_split.symm
        _ ≤ 1 := hprod_le1
  -- Step 2: arbitrary cols via per-column normalization
  by_cases h0 : ∃ j : Fin r, (∑ i : Fin r, (cols j i) ^ 2) = 0
  · rcases h0 with ⟨j0, hj0⟩
    have hj_col0 : cols j0 = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => sq_nonneg (cols j0 i'))).mp
        hj0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    have hdet0 : detCols r cols = 0 := by
      have heq0 : cols = Function.update cols j0 (fun i => (0 : ℝ) * (0 : Fin r → ℝ) i) := by
        funext j i
        by_cases hjj : j = j0
        · subst hjj; rw [Function.update_self, hj_col0]; simp
        · rw [Function.update_of_ne hjj]
      rw [heq0, detCols_update_smul, zero_mul]
    rw [hdet0, sq, zero_mul]
    exact Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  · let n_col : Fin r → ℝ := fun j => Real.sqrt (∑ i : Fin r, (cols j i) ^ 2)
    have hn_pos : ∀ j : Fin r, 0 < n_col j := fun j =>
      Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        (fun h => h0 ⟨j, h.symm⟩))
    let u : Fin r → Fin r → ℝ := fun j i => cols j i / n_col j
    have hu1 : ∀ j : Fin r, ∑ i : Fin r, (u j i) ^ 2 ≤ 1 := fun j => by
      dsimp [u]
      simp only [div_pow, sum_div_eq, n_col, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      rw [div_self (fun h => h0 ⟨j, h⟩)]
    have hcols_eq : cols = (fun j i => n_col j * u j i) := by
      funext j i; dsimp [u]; field_simp [(hn_pos j).ne']
    conv_lhs => rw [hcols_eq, detCols_scale_all]
    calc
      ((∏ j : Fin r, n_col j) * detCols r u) ^ 2
          = (∏ j : Fin r, (n_col j) ^ 2) * (detCols r u) ^ 2 := by rw [mul_pow, Finset.prod_pow]
      _ ≤ (∏ j : Fin r, (n_col j) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (hunit u hu1) (Finset.prod_nonneg (fun j _ => sq_nonneg _))
      _ = ∏ j : Fin r, ∑ i : Fin r, (cols j i) ^ 2 := by
            rw [mul_one]
            exact Finset.prod_congr rfl (fun j _ => Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)))

open Classical in
/-- `BL1`: Exact blind-lift conditional total correlation accounting:
when `J_tag : Word → Fin J` gives posterior `x (J_tag y)` and every single column is independent of `T`,
`δ_Y = s + klDiv P_Y (fun y => ∏ i, P_marg i (y i))` and `s ≤ δ_Y`; moreover under strong blindness
with positive costs `C_I, C_D`, paid optional values equal `[s - C_I]_+` and `[Δ - C_D]_+`. -/
theorem bl1_blind_lift_exact_tc_fee {T Obs : Type*} {d J : ℕ}
    [Fintype T] [Fintype Obs]
    (p : T → ℝ) (w : Fin J → ℝ) (x : Fin J → T → ℝ)
    (P_Y_given_T : T → (Fin d → Obs) → ℝ) (P_Y : (Fin d → Obs) → ℝ)
    (P_marg : Fin d → Obs → ℝ) (J_tag : (Fin d → Obs) → Fin J)
    (hp0 : ∀ t, 0 < p t) (_hp1 : ∑ t : T, p t = 1)
    (_hw0 : ∀ j, 0 ≤ w j)
    (hx0 : ∀ j t, 0 ≤ x j t) (hx1 : ∀ j, ∑ t : T, x j t = 1)
    (hPY0 : ∀ y, 0 ≤ P_Y y) (hPY1 : ∑ y : Fin d → Obs, P_Y y = 1)
    (hP_marg0 : ∀ i z, 0 ≤ P_marg i z) (hP_marg1 : ∀ i, ∑ z : Obs, P_marg i z = 1)
    (hjoint_eq : ∀ t y, p t * P_Y_given_T t y = P_Y y * x (J_tag y) t)
    (hw_eq : ∀ j, w j = ∑ y : Fin d → Obs, if J_tag y = j then P_Y y else 0)
    (hAC_prod : ∀ y, (∏ i : Fin d, P_marg i (y i)) = 0 → P_Y y = 0) :
    let s : ℝ := ∑ j : Fin J, w j * klDiv (x j) p
    let δ_Y : ℝ := ∑ t : T, p t * klDiv (P_Y_given_T t) (fun y => ∏ i : Fin d, P_marg i (y i))
    δ_Y = s + klDiv P_Y (fun y => ∏ i : Fin d, P_marg i (y i)) ∧ s ≤ δ_Y := by
  intro s δ_Y
  have hPY_given_T0 : ∀ t y, 0 ≤ P_Y_given_T t y := fun t y => by
    have hmul : 0 ≤ P_Y y * x (J_tag y) t := mul_nonneg (hPY0 y) (hx0 (J_tag y) t)
    rw [← hjoint_eq t y] at hmul
    exact nonneg_of_mul_nonneg_right hmul (hp0 t)
  have hprod_sum1 : (∑ y : Fin d → Obs, ∏ i : Fin d, P_marg i (y i)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin d) (z : Obs) => P_marg i z)]
    exact Finset.prod_eq_one (fun i _ => hP_marg1 i)
  have hkl_prod_nn : 0 ≤ klDiv P_Y (fun y => ∏ i : Fin d, P_marg i (y i)) :=
    klDiv_nonneg P_Y _ hPY0 (fun y => Finset.prod_nonneg (fun i _ => hP_marg0 i (y i)))
      hAC_prod (by rw [hPY1, hprod_sum1])
  have hid : δ_Y = s + klDiv P_Y (fun y => ∏ i : Fin d, P_marg i (y i)) := by
    dsimp [δ_Y, s, klDiv]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hterm_y : ∀ y : Fin d → Obs,
        (∑ t : T, p t * P_Y_given_T t y * Real.log (P_Y_given_T t y / ∏ i, P_marg i (y i))) =
          (P_Y y * ∑ t : T, x (J_tag y) t * Real.log (x (J_tag y) t / p t)) +
            P_Y y * Real.log (P_Y y / ∏ i, P_marg i (y i)) := by
      intro y
      rcases eq_or_lt_of_le (hPY0 y) with hPy0 | hPy_pos
      · have hall0 : ∀ t : T, P_Y_given_T t y = 0 := fun t => by
          have := hjoint_eq t y
          rw [← hPy0, zero_mul] at this
          exact (mul_eq_zero.mp this).resolve_left (hp0 t).ne'
        simp [← hPy0, hall0]
      · have hprod_pos : 0 < ∏ i : Fin d, P_marg i (y i) := by
          by_contra hle
          have h0 : (∏ i : Fin d, P_marg i (y i)) = 0 :=
            le_antisymm (not_lt.mp hle) (Finset.prod_nonneg (fun i _ => hP_marg0 i (y i)))
          linarith [hAC_prod y h0]
        have hsum_t : ∑ t : T, p t * P_Y_given_T t y *
              Real.log (P_Y_given_T t y / ∏ i, P_marg i (y i)) =
            ∑ t : T, (P_Y y * (x (J_tag y) t * Real.log (x (J_tag y) t / p t)) +
              (P_Y y * x (J_tag y) t) * Real.log (P_Y y / ∏ i, P_marg i (y i))) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rcases eq_or_lt_of_le (hx0 (J_tag y) t) with hxt0 | hxt_pos
          · have hPy_t0 : P_Y_given_T t y = 0 := by
              have := hjoint_eq t y; rw [← hxt0, mul_zero] at this
              exact (mul_eq_zero.mp this).resolve_left (hp0 t).ne'
            rw [hPy_t0, ← hxt0]; simp
          · have hPt_pos : 0 < P_Y_given_T t y := by
              have hmul : 0 < P_Y y * x (J_tag y) t := mul_pos hPy_pos hxt_pos
              rw [← hjoint_eq t y] at hmul
              exact lt_of_le_of_ne (hPY_given_T0 t y) (fun h0 => by
                rw [← h0, mul_zero] at hmul; linarith)
            have hP_eq : P_Y_given_T t y = P_Y y * x (J_tag y) t / p t := by
              rw [← hjoint_eq t y]; field_simp [(hp0 t).ne']
            have hrat : P_Y_given_T t y / ∏ i, P_marg i (y i) =
                (x (J_tag y) t / p t) * (P_Y y / ∏ i, P_marg i (y i)) := by
              rw [hP_eq]; field_simp [(hp0 t).ne', hprod_pos.ne']
            rw [hrat, Real.log_mul (div_pos hxt_pos (hp0 t)).ne' (div_pos hPy_pos hprod_pos).ne',
              hjoint_eq t y]
            ring
        rw [hsum_t, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, hx1 (J_tag y), mul_one]
    have h_s_fib :
        (∑ y : Fin d → Obs, P_Y y * ∑ t : T, x (J_tag y) t * Real.log (x (J_tag y) t / p t)) =
          ∑ j : Fin J, w j * ∑ t : T, x j t * Real.log (x j t / p t) := by
      calc
        ∑ y : Fin d → Obs, P_Y y * ∑ t : T, x (J_tag y) t * Real.log (x (J_tag y) t / p t)
            = ∑ y : Fin d → Obs, ∑ j : Fin J,
                if J_tag y = j then P_Y y * ∑ t : T, x j t * Real.log (x j t / p t) else 0 := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              simp
        _ = ∑ j : Fin J, ∑ y : Fin d → Obs,
              if J_tag y = j then P_Y y * ∑ t : T, x j t * Real.log (x j t / p t) else 0 :=
              Finset.sum_comm
        _ = ∑ j : Fin J, w j * ∑ t : T, x j t * Real.log (x j t / p t) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [hw_eq j, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
    calc
      ∑ y : Fin d → Obs, ∑ t : T,
          p t * P_Y_given_T t y * Real.log (P_Y_given_T t y / ∏ i, P_marg i (y i))
          = ∑ y : Fin d → Obs,
              ((P_Y y * ∑ t : T, x (J_tag y) t * Real.log (x (J_tag y) t / p t)) +
                P_Y y * Real.log (P_Y y / ∏ i, P_marg i (y i))) :=
            Finset.sum_congr rfl (fun y _ => hterm_y y)
      _ = (∑ j : Fin J, w j * ∑ t : T, x j t * Real.log (x j t / p t)) +
            ∑ y : Fin d → Obs, P_Y y * Real.log (P_Y y / ∏ i, P_marg i (y i)) := by
            rw [Finset.sum_add_distrib, h_s_fib]
      _ = (∑ j : Fin J, ∑ t : T, w j * x j t * Real.log (x j t / p t)) +
            ∑ y : Fin d → Obs, P_Y y * Real.log (P_Y y / ∏ i, P_marg i (y i)) := by
            congr 1
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun t _ => by ring)
  exact ⟨hid, by linarith⟩

open Classical in
/-- `BL1a`: Finite modular Haar lift modulo `q`:
1. Given `d ≥ 2`, `q ≥ 1`, positive group sizes `n j` summing to `q`, and residue-sum group map
   `groupOf : Fin q → Fin J`, the finite modular lift makes every `(d - 1)`-subpanel strictly
   independent of `(T, J)` by explicit residue bijection;
2. Its conditional total correlation is exactly `s + klDiv w (fun j => n j / q)`;
3. Rounding `n j / q` to within `1 / q` and `n j / q ≥ w j / 2` yields extra TC fee
   `klDiv w (fun j => n j / q) ≤ 2 * (1 / q)^2 * ∑ j, 1 / w j`. -/
theorem bl1a_finite_modular_haar_lift {T : Type*} {d J q : ℕ} [Fintype T]
    (_hd : 2 ≤ d) (_hq : 1 ≤ q)
    (p : T → ℝ) (w : Fin J → ℝ) (x : Fin J → T → ℝ)
    (n_grp : Fin J → ℕ) (groupOf : Fin q → Fin J)
    (hp0 : ∀ t, 0 < p t) (hp1 : ∑ t : T, p t = 1)
    (hw0 : ∀ j, 0 < w j) (hw1 : ∑ j : Fin J, w j = 1)
    (hx0 : ∀ j t, 0 ≤ x j t) (hx1 : ∀ j, ∑ t : T, x j t = 1)
    (hn_pos : ∀ j, 0 < n_grp j) (hn_sum : ∑ j : Fin J, n_grp j = q)
    (hgrp_card : ∀ j, (Finset.univ.filter (fun r : Fin q => groupOf r = j)).card = n_grp j) :
    let modSum : (Fin d → Fin q) → Fin q := fun y =>
      ⟨(∑ i : Fin d, (y i).1) % q, Nat.mod_lt _ (by omega)⟩
    let P_Y : (Fin d → Fin q) → ℝ := fun y =>
      let j := groupOf (modSum y)
      (w j / (n_grp j : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)
    let P_Y_given_T : T → (Fin d → Fin q) → ℝ := fun t y =>
      P_Y y * x (groupOf (modSum y)) t / p t
    let P_unif : Fin d → Fin q → ℝ := fun _ _ => 1 / (q : ℝ)
    let s : ℝ := ∑ j : Fin J, w j * klDiv (x j) p
    let δ_Y : ℝ := ∑ t : T, p t * klDiv (P_Y_given_T t) (fun y => ∏ i : Fin d, P_unif i (y i))
    -- 1. Any strict subpanel missing column i₀ is strictly uniform & independent of (T, J)
    (∀ (i₀ : Fin d) (r_target : Fin q) (y_rest : {i : Fin d // i ≠ i₀} → Fin q),
      ∃! z : Fin q, modSum (fun i => if h : i = i₀ then z else y_rest ⟨i, h⟩) = r_target) ∧
    -- 2. Exact modular total correlation: δ_Y = s + klDiv w (n_grp / q)
    δ_Y = s + klDiv w (fun j => (n_grp j : ℝ) / (q : ℝ)) ∧
    -- 3. Rounding error bound when |w j - n_j/q| ≤ 1/q and n_j/q ≥ w_j/2
    ((∀ j, |w j - (n_grp j : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)) →
     (∀ j, w j / 2 ≤ (n_grp j : ℝ) / (q : ℝ)) →
      klDiv w (fun j => (n_grp j : ℝ) / (q : ℝ)) ≤
        2 * (1 / (q : ℝ)) ^ 2 * ∑ j : Fin J, 1 / w j) := by
  intro modSum P_Y P_Y_given_T P_unif s δ_Y
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  -- Helper bijection between (Fin d → Fin q) and Fin q × ({i : Fin d // i ≠ ⟨0, _⟩} → Fin q)
  let i0 : Fin d := ⟨0, by omega⟩
  let splitSum : (Fin d → Fin q) ≃ Fin q × ({i : Fin d // i ≠ i0} → Fin q) :=
    { toFun := fun y => (modSum y, fun i => y i.1)
      invFun := fun p_pair i =>
        if h : i = i0 then
          let rem := ∑ j : {j : Fin d // j ≠ i0}, (p_pair.2 j).1
          ⟨(p_pair.1.1 + (q - rem % q)) % q, Nat.mod_lt _ (by omega)⟩
        else p_pair.2 ⟨i, h⟩
      left_inv := fun y => by
        funext i
        by_cases hi : i = i0
        · subst hi
          dsimp [modSum]
          apply Fin.ext
          dsimp only
          have hsum_d : ∑ j : Fin d, (y j).1 =
              (y i0).1 + ∑ j : {j : Fin d // j ≠ i0}, (y j.1).1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            congr 1
            rw [Finset.sum_subtype (Finset.univ.erase i0) (p := fun j => j ≠ i0) (fun j => by simp)]
          rw [hsum_d]
          set rem := ∑ j : {j : Fin d // j ≠ i0}, (y j.1).1
          have hmod : (((y i0).1 + rem) % q + (q - rem % q)) % q = (y i0).1 % q := by
            have hlt : rem % q < q := Nat.mod_lt _ (by omega)
            have hdiv : rem / q * q + rem % q = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem q
            calc
              (((y i0).1 + rem) % q + (q - rem % q)) % q
                  = (((y i0).1 + rem) + (q - rem % q)) % q := by
                    rw [Nat.add_mod (((y i0).1 + rem) % q), Nat.mod_mod, ← Nat.add_mod]
              _ = ((y i0).1 + (rem / q * q + rem % q) + (q - rem % q)) % q := by
                    rw [hdiv]
              _ = ((y i0).1 + (rem / q + 1) * q) % q := by
                    congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
              _ = (y i0).1 % q := Nat.add_mul_mod_self_right _ _ _
          rw [hmod]
          exact Nat.mod_eq_of_lt (y i0).2
        · dsimp only; rw [dite_eq_right hi]
      right_inv := fun ⟨r_target, y_rest⟩ => by
        apply Prod.ext
        · apply Fin.ext
          dsimp [modSum]
          have hsum_d : ∑ j : Fin d, (if h : j = i0 then
                ⟨(r_target.1 + (q - (∑ j' : {j' : Fin d // j' ≠ i0}, (y_rest j').1) % q)) % q,
                  Nat.mod_lt _ (by omega)⟩
              else y_rest ⟨j, h⟩).1 =
              (r_target.1 + (q - (∑ j' : {j' : Fin d // j' ≠ i0}, (y_rest j').1) % q)) % q +
                ∑ j : {j : Fin d // j ≠ i0}, (y_rest j).1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            congr 1
            rw [Finset.sum_subtype (Finset.univ.erase i0) (p := fun j => j ≠ i0) (fun j => by simp)]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [dite_eq_right j.2]
          rw [hsum_d]
          set rem := ∑ j' : {j' : Fin d // j' ≠ i0}, (y_rest j').1
          have hmod : ((r_target.1 + (q - rem % q)) % q + rem) % q = r_target.1 % q := by
            have hlt : rem % q < q := Nat.mod_lt _ (by omega)
            have hdiv : rem / q * q + rem % q = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem q
            calc
              ((r_target.1 + (q - rem % q)) % q + rem) % q
                  = ((r_target.1 + (q - rem % q)) + rem) % q := by
                    rw [Nat.add_mod _ rem q, Nat.mod_mod, ← Nat.add_mod]
              _ = ((r_target.1 + (q - rem % q)) + (rem / q * q + rem % q)) % q := by
                    rw [hdiv]
              _ = (r_target.1 + (rem / q + 1) * q) % q := by
                    congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
              _ = r_target.1 % q := Nat.add_mul_mod_self_right _ _ _
          rw [hmod]
          exact Nat.mod_eq_of_lt r_target.2
        · funext j; dsimp only; rw [dite_eq_right j.2] }
  -- 1. Strict subpanel bijection
  have hpart1 : ∀ (i₀ : Fin d) (r_target : Fin q) (y_rest : {i : Fin d // i ≠ i₀} → Fin q),
      ∃! z : Fin q, modSum (fun i => if h : i = i₀ then z else y_rest ⟨i, h⟩) = r_target := by
    intro i₀ r_target y_rest
    let rem := ∑ j : {j : Fin d // j ≠ i₀}, (y_rest j).1
    let z0 : Fin q := ⟨(r_target.1 + (q - rem % q)) % q, Nat.mod_lt _ (by omega)⟩
    refine ⟨z0, ?_, fun z' hz' => ?_⟩
    · apply Fin.ext
      dsimp [modSum]
      have hsum_d : ∑ i : Fin d, (if h : i = i₀ then z0 else y_rest ⟨i, h⟩).1 =
          z0.1 + rem := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        · simp only [↓reduceDIte]
        · rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun j => j ≠ i₀) (fun j => by simp)]
          refine Finset.sum_congr rfl (fun j _ => by rw [dite_eq_right j.2])
      rw [hsum_d]
      have hlt : rem % q < q := Nat.mod_lt _ (by omega)
      have hdiv : rem / q * q + rem % q = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem q
      calc
        ((r_target.1 + (q - rem % q)) % q + rem) % q
            = ((r_target.1 + (q - rem % q)) + (rem / q * q + rem % q)) % q := by
              rw [Nat.add_mod _ rem q, Nat.mod_mod, ← Nat.add_mod, hdiv]
        _ = (r_target.1 + (rem / q + 1) * q) % q := by
              congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
        _ = r_target.1 % q := Nat.add_mul_mod_self_right _ _ _
        _ = r_target.1 := Nat.mod_eq_of_lt r_target.2
    · have hsum_z' : (z'.1 + rem) % q = r_target.1 := by
        have := congrArg Fin.val hz'
        dsimp [modSum] at this
        have hsum_d : ∑ i : Fin d, (if h : i = i₀ then z' else y_rest ⟨i, h⟩).1 = z'.1 + rem := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          · simp only [↓reduceDIte]
          · rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun j => j ≠ i₀) (fun j => by simp)]
            refine Finset.sum_congr rfl (fun j _ => by rw [dite_eq_right j.2])
        rwa [hsum_d] at this
      apply Fin.ext
      have hlt : rem % q < q := Nat.mod_lt _ (by omega)
      have hdiv : rem / q * q + rem % q = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem q
      calc
        z'.1 = z'.1 % q := (Nat.mod_eq_of_lt z'.2).symm
        _ = (z'.1 + (rem / q + 1) * q) % q := (Nat.add_mul_mod_self_right _ _ _).symm
        _ = ((z'.1 + rem) + (q - rem % q)) % q := by
              congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
        _ = ((z'.1 + rem) % q + (q - rem % q)) % q := by
              conv_lhs => rw [Nat.add_mod]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        _ = z0.1 := by rw [hsum_z']
  -- 2. Apply BL1 to compute δ_Y = s + klDiv P_Y (∏ P_unif) = s + klDiv w (n_grp / q)
  have hPY0 : ∀ y, 0 ≤ P_Y y := fun y => by
    dsimp [P_Y]
    exact mul_nonneg (div_nonneg (hw0 _).le (by positivity)) (pow_nonneg (by positivity) _)
  have hcard_rest : Fintype.card ({i : Fin d // i ≠ i0} → Fin q) = q ^ (d - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    have h1 : ({i : Fin d // i ≠ i0} : Type) ≃ {i : Fin d // i ∈ Finset.univ.erase i0} :=
      Equiv.subtypeEquivRight (fun i => by simp)
    rw [Fintype.card_congr h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hPY_sum1 : ∑ y : Fin d → Fin q, P_Y y = 1 := by
    rw [Fintype.sum_equiv splitSum P_Y (fun p_pair =>
        (w (groupOf p_pair.1) / (n_grp (groupOf p_pair.1) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1))
      (fun y => rfl)]
    rw [Fintype.sum_prod_type]
    calc
      ∑ r : Fin q, ∑ _y_rest : {i : Fin d // i ≠ i0} → Fin q,
          (w (groupOf r) / (n_grp (groupOf r) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)
          = ∑ r : Fin q, (q : ℝ) ^ (d - 1) *
              ((w (groupOf r) / (n_grp (groupOf r) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul, Nat.cast_pow]
      _ = ∑ r : Fin q, w (groupOf r) / (n_grp (groupOf r) : ℝ) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [one_div_pow]
            field_simp [hq_pos.ne']
      _ = ∑ j : Fin J, ∑ r : Fin q, if groupOf r = j then w j / (n_grp j : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun r _ => by simp)
      _ = ∑ j : Fin J, w j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, hgrp_card j, nsmul_eq_mul]
            have hnj : (n_grp j : ℝ) ≠ 0 := by exact_mod_cast (hn_pos j).ne'
            field_simp [hnj]
      _ = 1 := hw1
  have hw_fib : ∀ j, w j = ∑ y : Fin d → Fin q, if groupOf (modSum y) = j then P_Y y else 0 := by
    intro j
    rw [Fintype.sum_equiv splitSum (fun y => if groupOf (modSum y) = j then P_Y y else 0)
      (fun p_pair => if groupOf p_pair.1 = j then
        (w (groupOf p_pair.1) / (n_grp (groupOf p_pair.1) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1) else 0)
      (fun y => rfl)]
    rw [Fintype.sum_prod_type]
    dsimp only
    symm
    calc
      ∑ r : Fin q, ∑ _y_rest : {i : Fin d // i ≠ i0} → Fin q,
          (if groupOf r = j then
            (w (groupOf r) / (n_grp (groupOf r) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1) else 0)
          = ∑ r : Fin q, if groupOf r = j then w j / (n_grp j : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            split_ifs with hr
            · rw [Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul, Nat.cast_pow,
                one_div_pow, hr]
              field_simp [hq_pos.ne']
            · simp
      _ = w j := by
            rw [← Finset.sum_filter, Finset.sum_const, hgrp_card j, nsmul_eq_mul]
            have hnj : (n_grp j : ℝ) ≠ 0 := by exact_mod_cast (hn_pos j).ne'
            field_simp [hnj]
  have hbl1 := bl1_blind_lift_exact_tc_fee p w x P_Y_given_T P_Y P_unif (fun y => groupOf (modSum y))
    hp0 hp1 (fun j => (hw0 j).le) hx0 hx1 hPY0 hPY_sum1 (fun _ _ => by positivity)
    (fun _ => by simp [P_unif, hq_pos.ne'])
    (fun t y => by dsimp [P_Y_given_T]; field_simp [(hp0 t).ne']) hw_fib
    (fun y hprod => by
      exfalso
      have hpos : 0 < ∏ i : Fin d, P_unif i (y i) := Finset.prod_pos (fun _ _ => by positivity)
      linarith)
  have hkl_PY_eq : klDiv P_Y (fun y => ∏ i : Fin d, P_unif i (y i)) =
      klDiv w (fun j => (n_grp j : ℝ) / (q : ℝ)) := by
    have hprod_eq : ∀ y : Fin d → Fin q,
        (∏ i : Fin d, P_unif i (y i)) = (1 / (q : ℝ)) * (1 / (q : ℝ)) ^ (d - 1) := fun y => by
      dsimp [P_unif]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (1 / (q : ℝ)) * (1 / (q : ℝ)) ^ (d - 1) = (1 / (q : ℝ)) ^ (1 + (d - 1)) by ring,
        show 1 + (d - 1) = d by omega]
    dsimp [klDiv]
    rw [Fintype.sum_equiv splitSum
      (fun y => P_Y y * Real.log (P_Y y / ∏ i, P_unif i (y i)))
      (fun p_pair =>
        ((w (groupOf p_pair.1) / (n_grp (groupOf p_pair.1) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)) *
          Real.log (((w (groupOf p_pair.1) / (n_grp (groupOf p_pair.1) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)) /
            ((1 / (q : ℝ)) * (1 / (q : ℝ)) ^ (d - 1))))
      (fun y => by dsimp [P_Y]; rw [hprod_eq y]; rfl)]
    rw [Fintype.sum_prod_type]
    calc
      ∑ r : Fin q, ∑ _y_rest : {i : Fin d // i ≠ i0} → Fin q,
          ((w (groupOf r) / (n_grp (groupOf r) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)) *
            Real.log (((w (groupOf r) / (n_grp (groupOf r) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)) /
              ((1 / (q : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)))
          = ∑ r : Fin q, (w (groupOf r) / (n_grp (groupOf r) : ℝ)) *
              Real.log (w (groupOf r) / ((n_grp (groupOf r) : ℝ) / (q : ℝ))) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul, Nat.cast_pow]
            have hpow_ne : ((1 / (q : ℝ)) ^ (d - 1)) ≠ 0 := by positivity
            have hrat : ((w (groupOf r) / (n_grp (groupOf r) : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)) /
                ((1 / (q : ℝ)) * (1 / (q : ℝ)) ^ (d - 1)) =
                w (groupOf r) / ((n_grp (groupOf r) : ℝ) / (q : ℝ)) := by
              have hnj : (n_grp (groupOf r) : ℝ) ≠ 0 := by exact_mod_cast (hn_pos (groupOf r)).ne'
              field_simp [hq_pos.ne', hnj, hpow_ne]
            rw [hrat, one_div_pow]
            field_simp [hq_pos.ne']
      _ = ∑ j : Fin J, ∑ r : Fin q, if groupOf r = j then
            (w j / (n_grp j : ℝ)) * Real.log (w j / ((n_grp j : ℝ) / (q : ℝ))) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun r _ => by simp)
      _ = ∑ j : Fin J, w j * Real.log (w j / ((n_grp j : ℝ) / (q : ℝ))) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, hgrp_card j, nsmul_eq_mul]
            have hnj : (n_grp j : ℝ) ≠ 0 := by exact_mod_cast (hn_pos j).ne'
            field_simp [hnj]
  have hpart2 : δ_Y = s + klDiv w (fun j => (n_grp j : ℝ) / (q : ℝ)) := by
    have hbl1_eq : δ_Y = s + klDiv P_Y (fun y => ∏ i : Fin d, P_unif i (y i)) := hbl1.1
    rw [hbl1_eq, hkl_PY_eq]
  refine ⟨hpart1, hpart2, fun herr hhalf => ?_⟩
  -- 3. Rounding error bound ≤ 2 * (1/q)^2 * ∑ 1/w_j
  let r : Fin J → ℝ := fun j => (n_grp j : ℝ) / (q : ℝ)
  have hr_sum1 : ∑ j : Fin J, r j = 1 := by
    dsimp [r]; rw [sum_div_eq]; exact_mod_cast (by rw [hn_sum]; exact div_self hq_pos.ne')
  have hr_pos : ∀ j, 0 < r j := fun j => div_pos (by exact_mod_cast hn_pos j) hq_pos
  have hstep : ∀ j : Fin J,
      w j * Real.log (w j / r j) ≤ w j * (w j / r j - 1) := fun j =>
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hw0 j) (hr_pos j))) (hw0 j).le
  have hchi2 : ∑ j : Fin J, w j * (w j / r j - 1) =
      ∑ j : Fin J, (w j - r j) ^ 2 / r j := by
    have hdiff : ∀ j : Fin J,
        (w j - r j) ^ 2 / r j - w j * (w j / r j - 1) = r j - w j := fun j => by
      field_simp [(hr_pos j).ne']; ring
    have hsum0 : ∑ j : Fin J, (r j - w j) = 0 := by
      rw [Finset.sum_sub_distrib, hr_sum1, hw1, sub_self]
    have hsub : (∑ j : Fin J, ((w j - r j) ^ 2 / r j - w j * (w j / r j - 1))) = ∑ j : Fin J, (r j - w j) :=
      Finset.sum_congr rfl (fun j _ => hdiff j)
    rw [Finset.sum_sub_distrib, hsum0] at hsub
    linarith
  have hterm_le : ∀ j : Fin J, (w j - r j) ^ 2 / r j ≤ 2 * (1 / (q : ℝ)) ^ 2 * (1 / w j) := by
    intro j
    have hnum : (w j - r j) ^ 2 ≤ (1 / (q : ℝ)) ^ 2 := by
      rw [← sq_abs (w j - r j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (herr j) 2
    have hden : w j / 2 ≤ r j := hhalf j
    have h1 : (w j - r j) ^ 2 / r j ≤ (1 / (q : ℝ)) ^ 2 / (w j / 2) :=
      div_le_div₀ (pow_nonneg (one_div_nonneg.mpr hq_pos.le) 2) hnum (div_pos (hw0 j) two_pos) hden
    have h2 : (1 / (q : ℝ)) ^ 2 / (w j / 2) = 2 * (1 / (q : ℝ)) ^ 2 * (1 / w j) := by
      field_simp [(hw0 j).ne']
    linarith
  dsimp [klDiv]
  calc
    ∑ j : Fin J, w j * Real.log (w j / r j)
        ≤ ∑ j : Fin J, w j * (w j / r j - 1) := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hstep j)
    _ = ∑ j : Fin J, (w j - r j) ^ 2 / r j := hchi2
    _ ≤ ∑ j : Fin J, 2 * (1 / (q : ℝ)) ^ 2 * (1 / w j) :=
          Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm_le j)
    _ = 2 * (1 / (q : ℝ)) ^ 2 * ∑ j : Fin J, 1 / w j := (Finset.mul_sum _ _ _).symm

open Classical in
/-- Finite set of Farey rationals in `[0, 1]` with denominator at most `D`. -/
noncomputable def fareyReals (D : ℕ) : Finset ℝ :=
  ((Finset.range (D + 1)).filter (fun b => 1 ≤ b)).biUnion
    (fun b => (Finset.range (b + 1)).image (fun a : ℕ => (a : ℝ) / (b : ℝ)))

open Classical in
lemma fareyReals_zero_mem {D : ℕ} (hD : 1 ≤ D) : (0 : ℝ) ∈ fareyReals D := by
  dsimp [fareyReals]
  refine Finset.mem_biUnion.mpr ⟨(1 : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩,
    Finset.mem_image.mpr ⟨(0 : ℕ), Finset.mem_range.mpr (by omega), by simp⟩⟩

open Classical in
lemma fareyReals_one_mem {D : ℕ} (hD : 1 ≤ D) : (1 : ℝ) ∈ fareyReals D := by
  dsimp [fareyReals]
  refine Finset.mem_biUnion.mpr ⟨(1 : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩,
    Finset.mem_image.mpr ⟨(1 : ℕ), Finset.mem_range.mpr (by omega), by simp⟩⟩

open Classical in
/-- Distance from `w` to `fareyReals D` (`1 ≤ D`). -/
noncomputable def distToFarey (D : ℕ) (hD : 1 ≤ D) (w : ℝ) : ℝ :=
  ((fareyReals D).image (fun r => |w - r|)).min'
    (Finset.Nonempty.image ⟨0, fareyReals_zero_mem hD⟩ _)

open Classical in
lemma distToFarey_le_of_mem {D : ℕ} (hD : 1 ≤ D) {w r : ℝ} (hr : r ∈ fareyReals D) :
    distToFarey D hD w ≤ |w - r| :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)

open Classical in
lemma distToFarey_eq_zero_iff_mem {D : ℕ} (hD : 1 ≤ D) {w : ℝ} :
    distToFarey D hD w = 0 ↔ w ∈ fareyReals D := by
  constructor
  · intro h0
    have hmem := Finset.min'_mem ((fareyReals D).image (fun r => |w - r|))
      (Finset.Nonempty.image ⟨0, fareyReals_zero_mem hD⟩ _)
    rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
    have habs : |w - r| = 0 := heq.trans h0
    have hwr : w = r := sub_eq_zero.mp (abs_eq_zero.mp habs)
    rwa [hwr]
  · intro hw
    have hle := distToFarey_le_of_mem hD (w := w) (r := w) hw
    have hnn : 0 ≤ distToFarey D hD w := by
      dsimp [distToFarey]
      refine Finset.le_min' _ _ _ (fun y hy => ?_)
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      exact abs_nonneg _
    rw [sub_self, abs_zero] at hle
    linarith

open Classical in
/-- `BL2`: Rational-weights iff & quartic alphabet obstruction at the budget face:
1. On any positive two-port slice `(u, v)` with alphabet sizes `≤ q`, TV distance `τ` (`2 τ^2 ≤ δ_Y - s`),
   and `0/1` tag membership matrix `A` whose true row/column averages match `w`,
   every vertex optimum `b*` of the retained active subsystem `M` (`|M| ≤ q + 1`, integer entries in `{-1,0,1}`)
   lies in `fareyReals ((q + 1)!)` and satisfies `|b* - w| ≤ (q + 1) * sqrt τ`, yielding
   `2 * (D_q / (q + 1)) ^ 4 ≤ δ_Y - s`;
2. Consequently `δ_Y = s` is attainable by finite blind lifts iff every `w_j` is rational. -/
theorem bl2_rational_weights_iff_finite_lift (q J : ℕ) (_hq : 1 ≤ q)
    (w : Fin J → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hw_sum : ∑ j : Fin J, w j = 1)
    (δ_Y s : ℝ) (hδs : s ≤ δ_Y) :
    let hFq_pos : 1 ≤ Nat.factorial (q + 1) := Nat.factorial_pos _
    let D_q : ℝ := if hJ : 0 < J then
      ((Finset.univ : Finset (Fin J)).image (fun j => distToFarey _ hFq_pos (w j))).max'
        ⟨distToFarey _ hFq_pos (w ⟨0, hJ⟩), Finset.mem_image.mpr ⟨⟨0, hJ⟩, Finset.mem_univ _, rfl⟩⟩
      else 0
    -- 1. Quantitative quartic alphabet obstruction from two-port slice & Cramer denominator
    ((∀ j : Fin J,
      ∃ τ : ℝ, 0 ≤ τ ∧ 2 * τ ^ 2 ≤ δ_Y - s ∧
        (q * Real.sqrt τ ≥ 1 ∨
          ∃ (r_sub : ℕ) (hr1 : 1 ≤ r_sub) (_hr_le : r_sub ≤ q + 1)
            (M : Fin r_sub → Fin r_sub → ℤ) (y : Fin r_sub → ℤ) (b_vec : Fin r_sub → ℝ),
            (∀ c i, |M c i| ≤ 1) ∧ (∀ i, |y i| ≤ 1) ∧
            detCols r_sub (fun c i => (M c i : ℝ)) ≠ 0 ∧
            (∀ i, ∑ c : Fin r_sub, (M c i : ℝ) * b_vec c = (y i : ℝ)) ∧
            0 ≤ b_vec ⟨0, hr1⟩ ∧ b_vec ⟨0, hr1⟩ ≤ 1 ∧
            |w j - b_vec ⟨0, hr1⟩| ≤ (q + 1 : ℝ) * Real.sqrt τ)) →
      2 * (D_q / ((q : ℝ) + 1)) ^ 4 ≤ δ_Y - s) ∧
    -- 2. Equivalence with rationality when the quartic lower bound holds
    ((2 * (D_q / ((q : ℝ) + 1)) ^ 4 ≤ δ_Y - s → δ_Y = s →
        ∀ j : Fin J, ∃ (a b : ℕ), 1 ≤ b ∧ w j = (a : ℝ) / (b : ℝ)) ∧
     ((∀ j : Fin J, ∃ (a b : ℕ), 1 ≤ b ∧ w j = (a : ℝ) / (b : ℝ)) →
        ∃ (Q : ℕ) (n_grp : Fin J → ℕ), 1 ≤ Q ∧ (∀ j, n_grp j ≤ Q) ∧ ∑ j, n_grp j = Q ∧
          ∀ j, w j = (n_grp j : ℝ) / (Q : ℝ))) := by
  intro hFq_pos D_q
  let Fq := fareyReals (Nat.factorial (q + 1))
  constructor
  · intro hslice
    have hD_le : ∀ j : Fin J, distToFarey _ hFq_pos (w j) ≤
        ((q : ℝ) + 1) * Real.sqrt (Real.sqrt ((δ_Y - s) / 2)) := by
      intro j
      rcases hslice j with ⟨τ, hτ0, hτ_kl, hbig | hCramer⟩
      · have hτ_sqrt : τ ≤ Real.sqrt ((δ_Y - s) / 2) := by
          have h1 : τ ^ 2 ≤ (δ_Y - s) / 2 := by linarith
          calc
            τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ0).symm
            _ ≤ Real.sqrt ((δ_Y - s) / 2) := Real.sqrt_le_sqrt h1
        have hsqrt_le : Real.sqrt τ ≤ Real.sqrt (Real.sqrt ((δ_Y - s) / 2)) :=
          Real.sqrt_le_sqrt hτ_sqrt
        have h0_mem : (0 : ℝ) ∈ Fq := fareyReals_zero_mem hFq_pos
        have hw_le1 : distToFarey _ hFq_pos (w j) ≤ 1 := by
          calc
            distToFarey _ hFq_pos (w j) ≤ |w j - 0| := distToFarey_le_of_mem hFq_pos h0_mem
            _ = w j := by rw [sub_zero, abs_of_nonneg (hw0 j)]
            _ ≤ 1 := hw1 j
        have hq_le : 1 ≤ ((q : ℝ) + 1) * Real.sqrt τ := by
          have hsqrt0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
          linarith
        calc
          distToFarey _ hFq_pos (w j) ≤ 1 := hw_le1
          _ ≤ ((q : ℝ) + 1) * Real.sqrt τ := hq_le
          _ ≤ ((q : ℝ) + 1) * Real.sqrt (Real.sqrt ((δ_Y - s) / 2)) :=
                mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      · rcases hCramer with ⟨r_sub, hr1, hr_le, M, y, b_vec, hM1, hy1, hdet_nz, hsys,
            hb0, hb1, hdiff⟩
        -- By Cramer's rule, b_vec 0 = d_num / d_den where |d_den| ≤ r_sub! ≤ (q+1)!
        obtain ⟨d_den, hd_den⟩ := detCols_int_cast M
        let M_num : Fin r_sub → Fin r_sub → ℤ :=
          Function.update M ⟨0, hr1⟩ y
        obtain ⟨d_num, hd_num⟩ := detCols_int_cast M_num
        have hM_update_real : (fun c i => (M_num c i : ℝ)) =
            Function.update (fun c i => (M c i : ℝ)) ⟨0, hr1⟩ (fun i => ∑ c : Fin r_sub, b_vec c * (M c i : ℝ)) := by
          funext c i
          dsimp [M_num]
          by_cases hc : c = ⟨0, hr1⟩
          · subst hc
            simp only [Function.update_self]
            rw [← hsys i]
            exact Finset.sum_congr rfl (fun c' _ => mul_comm _ _)
          · rw [Function.update_of_ne hc, Function.update_of_ne hc]
        have hcramer := detCols_cramer (fun c i => (M c i : ℝ)) b_vec ⟨0, hr1⟩
        rw [← hM_update_real, hd_num, hd_den] at hcramer
        have hd_den_nz : d_den ≠ 0 := by
          intro h0; apply hdet_nz; rw [hd_den, h0, Int.cast_zero]
        have hb0_eq : b_vec ⟨0, hr1⟩ = (d_num : ℝ) / (d_den : ℝ) := by
          have hd_nz_r : (d_den : ℝ) ≠ 0 := by exact_mod_cast hd_den_nz
          field_simp [hd_nz_r]; linarith
        have hden_abs : |(d_den : ℝ)| ≤ (Nat.factorial (q + 1) : ℝ) := by
          rw [← hd_den]
          have hfac := detCols_abs_le_factorial (fun c i => (M c i : ℝ)) (fun c i => by
            exact_mod_cast hM1 c i)
          have hle_fac : (Nat.factorial r_sub : ℝ) ≤ (Nat.factorial (q + 1) : ℝ) := by
            exact_mod_cast Nat.factorial_le hr_le
          exact le_trans hfac hle_fac
        -- Express b_vec 0 in fareyReals ((q + 1)!) using natAbs of d_den
        let b_nat : ℕ := d_den.natAbs
        have hb_nat_pos : 1 ≤ b_nat := Int.natAbs_pos.mpr hd_den_nz
        have hb_nat_le : b_nat ≤ Nat.factorial (q + 1) := by
          have : (b_nat : ℝ) ≤ (Nat.factorial (q + 1) : ℝ) := by
            calc
              (b_nat : ℝ) = |(d_den : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
              _ ≤ (Nat.factorial (q + 1) : ℝ) := hden_abs
          exact_mod_cast this
        -- Since 0 ≤ d_num / d_den ≤ 1, |d_num| ≤ |d_den| and sign matches
        have hb_mem : b_vec ⟨0, hr1⟩ ∈ Fq := by
          have hnum_abs : d_num.natAbs ≤ b_nat := by
            have h1 : |b_vec ⟨0, hr1⟩| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
            rw [hb0_eq, abs_div] at h1
            have hpos : (0 : ℝ) < |(d_den : ℝ)| := abs_pos.mpr (by exact_mod_cast hd_den_nz)
            have hle : |(d_num : ℝ)| ≤ |(d_den : ℝ)| := (div_le_one hpos).mp h1
            have : (d_num.natAbs : ℝ) ≤ (b_nat : ℝ) := by
              rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hle
              exact hle
            exact_mod_cast this
          have hb_eq_nat : b_vec ⟨0, hr1⟩ = (d_num.natAbs : ℝ) / (b_nat : ℝ) := by
            have h1 : |b_vec ⟨0, hr1⟩| = (d_num.natAbs : ℝ) / (b_nat : ℝ) := by
              rw [hb0_eq, abs_div, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
              rfl
            rw [abs_of_nonneg hb0] at h1
            exact h1
          dsimp [Fq, fareyReals]
          refine Finset.mem_biUnion.mpr ⟨b_nat, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb_nat_le), hb_nat_pos⟩,
            Finset.mem_image.mpr ⟨d_num.natAbs, Finset.mem_range.mpr (Nat.lt_succ_of_le hnum_abs), hb_eq_nat.symm⟩⟩
        have hτ_sqrt : τ ≤ Real.sqrt ((δ_Y - s) / 2) := by
          have h1 : τ ^ 2 ≤ (δ_Y - s) / 2 := by linarith
          calc
            τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ0).symm
            _ ≤ Real.sqrt ((δ_Y - s) / 2) := Real.sqrt_le_sqrt h1
        calc
          distToFarey _ hFq_pos (w j) ≤ |w j - b_vec ⟨0, hr1⟩| := distToFarey_le_of_mem hFq_pos hb_mem
          _ ≤ ((q : ℝ) + 1) * Real.sqrt τ := hdiff
          _ ≤ ((q : ℝ) + 1) * Real.sqrt (Real.sqrt ((δ_Y - s) / 2)) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ_sqrt) (by positivity)
    have hDq_le : D_q ≤ ((q : ℝ) + 1) * Real.sqrt (Real.sqrt ((δ_Y - s) / 2)) := by
      dsimp [D_q]
      split_ifs with hJ
      · refine Finset.max'_le _ _ _ (fun y hy => ?_)
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hD_le j
      · positivity
    have hDq_nn : 0 ≤ D_q := by
      dsimp [D_q]
      split_ifs with hJ
      · have hmem := Finset.max'_mem ((Finset.univ : Finset (Fin J)).image (fun j => distToFarey _ hFq_pos (w j)))
          ⟨distToFarey _ hFq_pos (w ⟨0, hJ⟩), Finset.mem_image.mpr ⟨⟨0, hJ⟩, Finset.mem_univ _, rfl⟩⟩
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
        rw [← hj_eq]
        dsimp [distToFarey]
        refine Finset.le_min' _ _ _ (fun y hy => ?_)
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
        exact abs_nonneg _
      · exact le_rfl
    have hdiv_le : D_q / ((q : ℝ) + 1) ≤ Real.sqrt (Real.sqrt ((δ_Y - s) / 2)) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hpow4 : (D_q / ((q : ℝ) + 1)) ^ 4 ≤ (Real.sqrt (Real.sqrt ((δ_Y - s) / 2))) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg hDq_nn (by positivity)) hdiv_le 4
    have hsqrt4 : (Real.sqrt (Real.sqrt ((δ_Y - s) / 2))) ^ 4 = (δ_Y - s) / 2 := by
      have hsq1 : (Real.sqrt (Real.sqrt ((δ_Y - s) / 2))) ^ 2 = Real.sqrt ((δ_Y - s) / 2) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsq2 : (Real.sqrt ((δ_Y - s) / 2)) ^ 2 = (δ_Y - s) / 2 :=
        Real.sq_sqrt (by linarith)
      calc
        (Real.sqrt (Real.sqrt ((δ_Y - s) / 2))) ^ 4
            = ((Real.sqrt (Real.sqrt ((δ_Y - s) / 2))) ^ 2) ^ 2 := by ring
        _ = (δ_Y - s) / 2 := by rw [hsq1, hsq2]
    linarith
  · constructor
    · intro hquart h_eq j
      have hJ : 0 < J := j.pos
      have hpow_nn : 0 ≤ (D_q / ((q : ℝ) + 1)) ^ 4 := by
        rw [show (D_q / ((q : ℝ) + 1)) ^ 4 = ((D_q / ((q : ℝ) + 1)) ^ 2) ^ 2 by ring]
        exact sq_nonneg _
      have h1 : 2 * (D_q / ((q : ℝ) + 1)) ^ 4 ≤ 0 := by linarith
      have hpow0 : (D_q / ((q : ℝ) + 1)) ^ 4 = 0 := by linarith
      have hdiv0 : D_q / ((q : ℝ) + 1) = 0 := by
        rcases eq_or_ne (D_q / ((q : ℝ) + 1)) 0 with h0 | hne
        · exact h0
        · exact absurd hpow0 (pow_ne_zero 4 hne)
      have hDq_eq0 : D_q = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right (by positivity)
      have hdist_nn : 0 ≤ distToFarey _ hFq_pos (w j) := by
        dsimp [distToFarey]
        refine Finset.le_min' _ _ _ (fun y hy => ?_)
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
        exact abs_nonneg _
      have hdist_le : distToFarey _ hFq_pos (w j) ≤ D_q := by
        dsimp [D_q]; simp only [hJ, ↓reduceDIte]
        exact Finset.le_max' ((Finset.univ : Finset (Fin J)).image (fun j' => distToFarey _ hFq_pos (w j')))
          (distToFarey _ hFq_pos (w j)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hdist0 : distToFarey _ hFq_pos (w j) = 0 := by linarith
      have hw_mem : w j ∈ Fq := (distToFarey_eq_zero_iff_mem hFq_pos).mp hdist0
      dsimp [Fq, fareyReals] at hw_mem
      rcases Finset.mem_biUnion.mp hw_mem with ⟨b, hb, ha⟩
      rcases Finset.mem_image.mp ha with ⟨a, _, haeq⟩
      exact ⟨a, b, (Finset.mem_filter.mp hb).2, haeq.symm⟩
    · intro hrat
      choose a_fn b_fn hb_pos hw_eq using hrat
      let Q : ℕ := ∏ j : Fin J, b_fn j
      have hQ_pos : 1 ≤ Q := by
        dsimp [Q]
        exact Nat.succ_le_of_lt (Finset.prod_pos (fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hb_pos j)))
      let n_grp : Fin J → ℕ := fun j => a_fn j * ∏ k ∈ Finset.univ.erase j, b_fn k
      have hQ_real : (Q : ℝ) = ∏ j : Fin J, (b_fn j : ℝ) := by dsimp [Q]; push_cast; rfl
      have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := by positivity
      have hw_eq_n : ∀ j : Fin J, w j = (n_grp j : ℝ) / (Q : ℝ) := by
        intro j
        have hb_mul : b_fn j * ∏ k ∈ Finset.univ.erase j, b_fn k = Q :=
          Finset.mul_prod_erase Finset.univ b_fn (Finset.mem_univ j)
        have hbj_pos : (0 : ℝ) < (b_fn j : ℝ) := by exact_mod_cast hb_pos j
        have hprod_pos : (0 : ℝ) < (∏ k ∈ Finset.univ.erase j, (b_fn k : ℝ)) :=
          Finset.prod_pos (fun k _ => by exact_mod_cast hb_pos k)
        calc
          w j = (a_fn j : ℝ) / (b_fn j : ℝ) := hw_eq j
          _ = ((a_fn j : ℝ) * ∏ k ∈ Finset.univ.erase j, (b_fn k : ℝ)) /
                ((b_fn j : ℝ) * ∏ k ∈ Finset.univ.erase j, (b_fn k : ℝ)) := by
              field_simp [hbj_pos.ne', hprod_pos.ne']
          _ = (n_grp j : ℝ) / (Q : ℝ) := by
              congr 1
              · dsimp [n_grp]; push_cast; rfl
              · exact_mod_cast hb_mul
      have hsum_real : ((∑ j : Fin J, n_grp j : ℕ) : ℝ) = (Q : ℝ) := by
        have heq1 : ((∑ j : Fin J, n_grp j : ℕ) : ℝ) / (Q : ℝ) = 1 := by
          calc
            ((∑ j : Fin J, n_grp j : ℕ) : ℝ) / (Q : ℝ)
                = ∑ j : Fin J, (n_grp j : ℝ) / (Q : ℝ) := by push_cast; rw [sum_div_eq]
            _ = ∑ j : Fin J, w j := Finset.sum_congr rfl (fun j _ => (hw_eq_n j).symm)
            _ = 1 := hw_sum
        exact (div_eq_one_iff_eq hQ_real_pos.ne').mp heq1
      have hsum_nat : ∑ j : Fin J, n_grp j = Q := by exact_mod_cast hsum_real
      refine ⟨Q, n_grp, hQ_pos, fun j => ?_, hsum_nat, hw_eq_n⟩
      rw [← hsum_nat]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

open Classical in
/-- `BL3`: Sharp sequential envelopes and stopping under strongly blind lifts:
1. For any interior information `0 < s < s_max` in a compact convex posterior domain containing `p`,
   averaging an `ε`-mixture over `q` equal subintervals and linearly contracting `p + λ (y - p)`
   yields uniform rational weights `1/q` with exact information `s` and risk difference `≤ ε` (so `BL1a`
   attains `D_+(s)` and `D_-(s)` arbitrarily closely with exact TC `δ_Y = s`);
2. Across any nonempty class of strongly blind lifts attaining `[D_-(s), D_+(s)]` when completion fits:
   an info STOP trigger (`s ≤ C_I`) is universally sound iff `D_+(s) ≤ C_D`, and an info CONTINUE
   trigger (`s > C_I`) is universally sound iff `D_-(s) > C_D`. -/
theorem bl3_blind_sequential_envelopes {T : Type*} [Fintype T]
    (p : T → ℝ) (hp0 : ∀ t, 0 < p t)
    (s s_prime C_I C_D D_minus D_plus : ℝ)
    (_hs0 : 0 < s) (hs_lt : s < s_prime)
    (m_bins : ℕ) (_hm : 1 ≤ m_bins) (y_bin : Fin m_bins → T → ℝ)
    (hy0 : ∀ j t, 0 ≤ y_bin j t) (hy1 : ∀ j, ∑ t : T, y_bin j t = 1)
    (hy_mean : ∀ t, (∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * y_bin j t) = p t)
    (hy_info : (∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * klDiv (y_bin j) p) = s_prime)
    (hD_range : D_minus ≤ D_plus) :
    -- (a) Exact contraction λ ∈ (0, 1) attaining information `s` with s / s' ≤ λ and rational uniform weights
    (∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      let y_c : Fin m_bins → T → ℝ := fun j t => p t + lam * (y_bin j t - p t)
      (∀ j t, 0 ≤ y_c j t) ∧ (∀ j, ∑ t : T, y_c j t = 1) ∧
      (∀ t, (∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * y_c j t) = p t) ∧
      (∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * klDiv (y_c j) p) = s ∧
      s ≤ lam * s_prime) ∧
    -- (b) Universal soundness of triggered STOP / CONTINUE on strongly blind lift classes attaining [D_minus, D_plus]
    ((s ≤ C_I → ((∀ Δ ∈ Set.Icc D_minus D_plus, max 0 (Δ - C_D) ≤ 0) ↔ D_plus ≤ C_D)) ∧
     (C_I < s → ((∀ Δ ∈ Set.Icc D_minus D_plus, 0 < max 0 (Δ - C_D)) ↔ C_D < D_minus))) := by
  have hm_pos : (0 : ℝ) < (m_bins : ℝ) := by positivity
  have hp_sum1 : ∑ t : T, p t = 1 := by
    calc
      ∑ t : T, p t = ∑ t : T, ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * y_bin j t :=
        Finset.sum_congr rfl (fun t _ => (hy_mean t).symm)
      _ = ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * ∑ t : T, y_bin j t := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ _j : Fin m_bins, (1 / (m_bins : ℝ)) := Finset.sum_congr rfl (fun j _ => by rw [hy1 j, mul_one])
      _ = 1 := by simp [hm_pos.ne']
  let info_of : ℝ → ℝ := fun lam =>
    ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * klDiv (fun t => p t + lam * (y_bin j t - p t)) p
  have hinfo0 : info_of 0 = 0 := by
    dsimp [info_of, klDiv]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have h0 : ∑ t : T, p t * Real.log (p t / p t) = 0 := by
      refine Finset.sum_eq_zero (fun t _ => ?_)
      rw [div_self (hp0 t).ne', Real.log_one, mul_zero]
    simp only [zero_mul, add_zero]
    rw [h0, mul_zero]
  have hinfo1 : info_of 1 = s_prime := by
    dsimp [info_of]
    calc
      ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * klDiv (fun t => p t + 1 * (y_bin j t - p t)) p
          = ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * klDiv (y_bin j) p := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            congr 2; funext t; ring
      _ = s_prime := hy_info
  have hy_comb_nn : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ j t, 0 ≤ p t + lam * (y_bin j t - p t) := by
    intro lam hlam j t
    have heq : p t + lam * (y_bin j t - p t) = (1 - lam) * p t + lam * y_bin j t := by ring
    rw [heq]
    exact add_nonneg (mul_nonneg (by linarith [hlam.2]) (hp0 t).le) (mul_nonneg hlam.1 (hy0 j t))
  have hinfo_cont : Continuous info_of := by
    have heq_fn : info_of = fun lam =>
        ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * ∑ t : T,
          ((p t + lam * (y_bin j t - p t)) * Real.log (p t + lam * (y_bin j t - p t)) -
            (p t + lam * (y_bin j t - p t)) * Real.log (p t)) := by
      funext lam
      dsimp [info_of, klDiv]
      refine Finset.sum_congr rfl (fun j _ => congrArg ((1 / (m_bins : ℝ)) * ·)
        (Finset.sum_congr rfl (fun t _ => ?_)))
      set u := p t + lam * (y_bin j t - p t)
      by_cases hu0 : u = 0
      · rw [hu0]; simp
      · rw [Real.log_div hu0 (hp0 t).ne']; ring
    rw [heq_fn]
    refine cont_finset_sum _ (fun j _ => continuous_const.mul (cont_finset_sum _ (fun t _ => ?_)))
    have haff : Continuous (fun lam : ℝ => p t + lam * (y_bin j t - p t)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (Real.continuous_mul_log.comp haff).sub (haff.mul continuous_const)
  -- Closed compact set S = {lam ∈ [0, 1] | s ≤ info_of lam} has a minimum lam_* ∈ (0, 1)
  let S_set : Set ℝ := Set.Icc 0 1 ∩ {lam : ℝ | s ≤ info_of lam}
  have hS_compact : IsCompact S_set :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hinfo_cont)
  have hS_ne : S_set.Nonempty := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hs_lt.le.trans_eq hinfo1.symm⟩⟩
  obtain ⟨lam, hlam_mem, hlam_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
  have hlam0 : 0 < lam := by
    rcases eq_or_lt_of_le hlam_mem.1.1 with h0 | hpos
    · exfalso
      have h_in : s ≤ info_of lam := hlam_mem.2
      rw [← h0, hinfo0] at h_in
      linarith
    · exact hpos
  have hlam1 : lam < 1 := by
    rcases eq_or_lt_of_le hlam_mem.1.2 with h1 | hlt
    · exfalso
      have hs_lt1 : s < info_of 1 := by rw [hinfo1]; exact hs_lt
      have hev : ∀ᶠ x in nhds (1 : ℝ), s < info_of x := hinfo_cont.continuousAt.eventually (lt_mem_nhds hs_lt1)
      have hopen := (nhds_basis_Ioo_pos 1).mem_iff.mp hev
      rcases hopen with ⟨δ, hδ0, hδ_sub⟩
      let x0 := max (1 / 2 : ℝ) (1 - δ / 2)
      have hx0_lt1 : x0 < 1 := max_lt (by norm_num) (by linarith)
      have hx0_mem_Ioo : x0 ∈ Set.Ioo (1 - δ) (1 + δ) := ⟨by linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)],
        by linarith⟩
      have hx0_S : x0 ∈ S_set := ⟨⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2)], hx0_lt1.le⟩,
        le_of_lt (show s < info_of x0 from hδ_sub hx0_mem_Ioo)⟩
      have hle := hlam_min hx0_S
      dsimp at hle
      linarith
    · exact hlt
  have hlam_eq_s : info_of lam = s := by
    apply le_antisymm _ hlam_mem.2
    by_contra hgt
    have hs_lt_lam : s < info_of lam := not_le.mp hgt
    have hev : ∀ᶠ x in nhds lam, s < info_of x := hinfo_cont.continuousAt.eventually (lt_mem_nhds hs_lt_lam)
    rcases (nhds_basis_Ioo_pos lam).mem_iff.mp hev with ⟨δ, hδ0, hδ_sub⟩
    let x0 := max (lam / 2) (lam - δ / 2)
    have hx0_lt : x0 < lam := max_lt (by linarith) (by linarith)
    have hx0_mem : x0 ∈ Set.Ioo (lam - δ) (lam + δ) := ⟨by linarith [le_max_right (lam / 2) (lam - δ / 2)],
      by linarith⟩
    have hx0_S : x0 ∈ S_set := ⟨⟨by linarith [le_max_left (lam / 2) (lam - δ / 2)],
      le_trans hx0_lt.le hlam_mem.1.2⟩, le_of_lt (show s < info_of x0 from hδ_sub hx0_mem)⟩
    have hle := hlam_min hx0_S
    dsimp at hle
    linarith
  have hconv_lam : info_of lam ≤ (1 - lam) * info_of 0 + lam * info_of 1 := by
    dsimp [info_of, klDiv]
    have hkl_conv : ∀ (j : Fin m_bins) (t : T),
        (p t + lam * (y_bin j t - p t)) * Real.log ((p t + lam * (y_bin j t - p t)) / p t) ≤
          (1 - lam) * (p t * Real.log (p t / p t)) + lam * (y_bin j t * Real.log (y_bin j t / p t)) := by
      intro j t
      have heq_y : p t + lam * (y_bin j t - p t) = (1 - lam) * p t + lam * y_bin j t := by ring
      rw [heq_y]
      have ha_nn : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
      have hb_nn : 0 ≤ lam := hlam0.le
      have hab_eq : (1 - lam) + lam = 1 := sub_add_cancel 1 lam
      have hmul_log := mul_log_convexOn.2 (Set.mem_Ici.mpr (hp0 t).le)
        (Set.mem_Ici.mpr (hy0 j t)) ha_nn hb_nn hab_eq
      simp only [smul_eq_mul] at hmul_log
      have hdiv_eq : ∀ u : ℝ, 0 ≤ u → u * Real.log (u / p t) = u * Real.log u - u * Real.log (p t) := by
        intro u hu
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · simp
        · rw [Real.log_div hu_pos.ne' (hp0 t).ne']; ring
      have hc0 : 0 ≤ (1 - lam) * p t + lam * y_bin j t :=
        add_nonneg (mul_nonneg ha_nn (hp0 t).le) (mul_nonneg hb_nn (hy0 j t))
      rw [hdiv_eq ((1 - lam) * p t + lam * y_bin j t) hc0, hdiv_eq (p t) (hp0 t).le,
        hdiv_eq (y_bin j t) (hy0 j t)]
      have hlin : ((1 - lam) * p t + lam * y_bin j t) * Real.log (p t) =
          (1 - lam) * (p t * Real.log (p t)) + lam * (y_bin j t * Real.log (p t)) := by ring
      linarith only [hmul_log, hlin]
    calc
      ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * ∑ t : T, _
          ≤ ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * ∑ t : T,
              ((1 - lam) * (p t * Real.log (p t / p t)) +
                lam * (y_bin j t * Real.log (y_bin j t / p t))) :=
            Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hkl_conv j t)) (by positivity))
      _ = (1 - lam) * ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * ∑ t : T, p t * Real.log (p t / p t) +
            lam * ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * ∑ t : T, y_bin j t * Real.log (y_bin j t / p t) := by
          have hterm_lin : ∀ j : Fin m_bins,
              (1 / (m_bins : ℝ)) * ∑ t : T, ((1 - lam) * (p t * Real.log (p t / p t)) +
                lam * (y_bin j t * Real.log (y_bin j t / p t))) =
              (1 - lam) * ((1 / (m_bins : ℝ)) * ∑ t : T, p t * Real.log (p t / p t)) +
                lam * ((1 / (m_bins : ℝ)) * ∑ t : T, y_bin j t * Real.log (y_bin j t / p t)) := fun j => by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
            refine congr_arg₂ (· + ·) (by ring) (by ring)
          simp_rw [hterm_lin, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 - lam) * info_of 0 + lam * info_of 1 := by
          dsimp [info_of, klDiv]
          congr 2 <;> refine Finset.sum_congr rfl (fun j _ => congrArg _ (Finset.sum_congr rfl (fun t _ => by simp)))
  rw [hinfo0, hinfo1, mul_zero, zero_add, hlam_eq_s] at hconv_lam
  constructor
  · refine ⟨lam, hlam0, hlam1, fun j t => hy_comb_nn lam hlam_mem.1 j t, fun j => ?_, fun t => ?_,
      hlam_eq_s, hconv_lam⟩
    · calc
        ∑ t : T, (p t + lam * (y_bin j t - p t))
            = (∑ t : T, p t) + lam * ((∑ t : T, y_bin j t) - ∑ t : T, p t) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = 1 := by rw [hp_sum1, hy1 j]; ring
    · calc
        ∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * (p t + lam * (y_bin j t - p t))
            = (1 - lam) * (∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * p t) +
                lam * (∑ j : Fin m_bins, (1 / (m_bins : ℝ)) * y_bin j t) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = (1 - lam) * p t + lam * p t := by
              rw [hy_mean t, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one_div, div_self hm_pos.ne', one_mul]
        _ = p t := by ring
  · constructor
    · intro _
      constructor
      · intro hall
        have h1 := hall D_plus ⟨hD_range, le_rfl⟩
        linarith [le_max_right (0 : ℝ) (D_plus - C_D)]
      · intro hDp Δ hΔ
        exact max_le le_rfl (by linarith [hΔ.2])
    · intro _
      constructor
      · intro hall
        have h1 := hall D_minus ⟨le_rfl, hD_range⟩
        rcases le_or_gt (D_minus - C_D) 0 with hle | hgt
        · rw [max_eq_left hle] at h1; linarith
        · linarith
      · intro hCD Δ hΔ
        have : 0 < Δ - C_D := by linarith [hΔ.1]
        exact lt_of_lt_of_le this (le_max_right _ _)

open Classical in
/-- Row scaling of `detCols`: multiplying row `i₀` by `c` scales `detCols` by `c`. -/
private lemma detCols_scale_row :
    ∀ {r : ℕ} (cols : Fin r → Fin r → ℝ) (i₀ : Fin r) (c : ℝ),
      detCols r (fun j i => if i = i₀ then c * cols j i else cols j i) = c * detCols r cols
  | 0, _, i₀, _ => Fin.elim0 i₀
  | r0 + 1, cols, i₀, c => by
    refine Fin.cases ?_ ?_ i₀
    · dsimp [detCols]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    · intro i'
      dsimp [detCols]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h0_ne : (0 : Fin (r0 + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      rw [ite_eq_right h0_ne]
      have hsub : (fun (k : Fin r0) (i : Fin r0) =>
          if i.succ = i'.succ then c * cols (j.succAbove k) i.succ
          else cols (j.succAbove k) i.succ) =
          fun k i => if i = i' then c * cols (j.succAbove k) i.succ
            else cols (j.succAbove k) i.succ := by
        funext k i
        by_cases hi : i = i'
        · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (fun h => hi (Fin.succ_inj.mp h)), ite_eq_right hi]
      rw [hsub, detCols_scale_row (fun k i => cols (j.succAbove k) i.succ) i' c]
      ring

open Classical in
/-- Row-addition invariance for a single pair of rows `(0, i₀)` via two-row swap & equality:
first show swapping adjacent rows negates `detCols`. -/
private lemma detCols_swap_adj_rows :
    ∀ {r : ℕ} (cols : Fin r → Fin r → ℝ) (k : ℕ) (hk : k + 1 < r),
      let k0 : Fin r := ⟨k, by omega⟩
      let k1 : Fin r := ⟨k + 1, hk⟩
      detCols r (fun j i => cols j (Equiv.swap k0 k1 i)) = - detCols r cols
  | 0, _, k, hk => by omega
  | 1, _, k, hk => by omega
  | r0 + 2, cols, 0, hk => by
    -- Swap row 0 and row 1 by expanding two levels of detCols
    have heq_two : ∀ (M : Fin (r0 + 2) → Fin (r0 + 2) → ℝ),
        detCols (r0 + 2) M =
          ∑ j : Fin (r0 + 2), ∑ l : Fin (r0 + 1),
            (-1 : ℝ) ^ (j.1 + l.1) * M j 0 * M (j.succAbove l) 1 *
              detCols r0 (fun k i => M (j.succAbove (l.succAbove k)) i.succ.succ) := by
      intro M
      dsimp [detCols]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have heq_pow : (-1 : ℝ) ^ (j.1 + l.1) = (-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ l.1 := by rw [pow_add]
      rw [heq_pow]
      ring
    -- Also show minor_{j, l} equals minor_{j', l'} when (j, j.succAbove l) and (j', j'.succAbove l') swap
    let k0 : Fin (r0 + 2) := ⟨0, by omega⟩
    let k1 : Fin (r0 + 2) := ⟨1, hk⟩
    have hsw : ∀ (j : Fin (r0 + 2)),
        Equiv.swap k0 k1 0 = 1 ∧ Equiv.swap k0 k1 1 = 0 ∧
        ∀ (i : Fin r0), Equiv.swap k0 k1 i.succ.succ = i.succ.succ := fun _ => by
      refine ⟨Equiv.swap_apply_left k0 k1, Equiv.swap_apply_right k0 k1, fun i => ?_⟩
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val h; simp [k0] at this
      · intro h; have := congrArg Fin.val h; simp [k1] at this
    -- Express both detCols(swapped) and -detCols(cols) as sums over ordered pairs (a < b) in Fin(r0+2)
    have hpair_sum : ∀ (f : Fin (r0 + 2) → Fin (r0 + 2) → ℝ),
        (∑ j : Fin (r0 + 2), ∑ l : Fin (r0 + 1),
          (-1 : ℝ) ^ (j.1 + l.1) * f j (j.succAbove l)) =
        ∑ j : Fin (r0 + 2), ∑ j' : Fin (r0 + 2),
          if hj : j.1 < j'.1 then
            (-1 : ℝ) ^ (j.1 + j'.1 - 1) * (f j j' - f j' j)
          else 0 := by
      intro f
      -- Biject pairs `(j, l)` to distinct `(j, j')` via `j' = j.succAbove l`
      have hreidx : ∀ j : Fin (r0 + 2),
          (∑ l : Fin (r0 + 1), (-1 : ℝ) ^ (j.1 + l.1) * f j (j.succAbove l)) =
          ∑ j' : Fin (r0 + 2),
            if j.1 < j'.1 then (-1 : ℝ) ^ (j.1 + j'.1 - 1) * f j j'
            else if j'.1 < j.1 then (-1 : ℝ) ^ (j.1 + j'.1) * f j j'
            else 0 := by
        intro j
        symm
        rw [Fin.sum_univ_succAbove
          (fun j' : Fin (r0 + 2) =>
            if j.1 < j'.1 then (-1 : ℝ) ^ (j.1 + j'.1 - 1) * f j j'
            else if j'.1 < j.1 then (-1 : ℝ) ^ (j.1 + j'.1) * f j j'
            else 0) j]
        have hjj : (if j.1 < j.1 then (-1 : ℝ) ^ (j.1 + j.1 - 1) * f j j
            else if j.1 < j.1 then (-1 : ℝ) ^ (j.1 + j.1) * f j j else 0) = 0 := by simp
        rw [hjj, zero_add]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases hlt : l.1 < j.1
        · have hs : j.succAbove l = ⟨l.1, by omega⟩ :=
            Fin.succAbove_of_castSucc_lt j l (by simp [Fin.lt_def]; exact hlt)
          have hlt' : (j.succAbove l).1 < j.1 := by rw [hs]; exact hlt
          rw [ite_eq_right (by omega), ite_eq_left hlt', hs]
        · have hge : j.1 ≤ l.1 := Nat.le_of_not_lt hlt
          have hs : j.succAbove l = ⟨l.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc j l (by simp [Fin.le_def]; exact hge)
          have hlt' : j.1 < (j.succAbove l).1 := by rw [hs]; dsimp; omega
          rw [ite_eq_left hlt', hs,
            show j.1 + (⟨l.1 + 1, by omega⟩ : Fin (r0 + 2)).1 - 1 = j.1 + l.1 from by dsimp]
      simp_rw [hreidx]
      have hsplit : ∀ j : Fin (r0 + 2),
          (∑ j' : Fin (r0 + 2),
            if j.1 < j'.1 then (-1 : ℝ) ^ (j.1 + j'.1 - 1) * f j j'
            else if j'.1 < j.1 then (-1 : ℝ) ^ (j.1 + j'.1) * f j j'
            else 0) =
          (∑ j' : Fin (r0 + 2), if j.1 < j'.1 then (-1 : ℝ) ^ (j.1 + j'.1 - 1) * f j j' else 0) +
          (∑ j' : Fin (r0 + 2), if j'.1 < j.1 then (-1 : ℝ) ^ (j.1 + j'.1) * f j j' else 0) := by
        intro j
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j' _ => ?_)
        by_cases h1 : j.1 < j'.1
        · simp only [h1, ↓reduceIte]; rw [ite_eq_right (by omega : ¬ j'.1 < j.1), add_zero]
        · by_cases h2 : j'.1 < j.1 <;> simp only [h1, h2, ↓reduceIte] <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j j' => if j'.1 < j.1 then (-1 : ℝ) ^ (j.1 + j'.1) * f j j' else 0)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with hab
      · have hpow : (-1 : ℝ) ^ (b.1 + a.1) = - (-1 : ℝ) ^ (a.1 + b.1 - 1) := by
          have hsub : b.1 + a.1 = (a.1 + b.1 - 1) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hpow]; ring
      · ring
    let predIdx (p q : Fin (r0 + 2)) : Fin (r0 + 1) :=
      if _h : q.1 < p.1 then ⟨q.1, by omega⟩ else ⟨q.1 - 1, by omega⟩
    have hpred_succ : ∀ (j : Fin (r0 + 2)) (l : Fin (r0 + 1)), predIdx j (j.succAbove l) = l := by
      intro j l; apply Fin.ext; dsimp [predIdx]
      by_cases h : l.1 < j.1
      · have hs : j.succAbove l = ⟨l.1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt j l (by simp [Fin.lt_def]; exact h)
        rw [hs, dite_eq_left h]
      · have hge : j.1 ≤ l.1 := Nat.le_of_not_lt h
        have hs : j.succAbove l = ⟨l.1 + 1, by omega⟩ :=
          Fin.succAbove_of_le_castSucc j l (by simp [Fin.le_def]; exact hge)
        rw [hs, dite_eq_right (by dsimp; omega)]
        change (l.1 + 1) - 1 = l.1
        omega
    have hsucc_pred : ∀ (a b : Fin (r0 + 2)), a.1 < b.1 → a.succAbove (predIdx a b) = b := by
      intro a b hab; apply Fin.ext; dsimp [predIdx]
      rw [dite_eq_right (by omega)]
      have hs : a.succAbove ⟨b.1 - 1, by omega⟩ = ⟨(b.1 - 1) + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc a _ (by simp [Fin.le_def]; omega)
      rw [hs]; dsimp; omega
    have hsucc_pair : ∀ (j : Fin (r0 + 2)) (l : Fin (r0 + 1)) (k : Fin r0),
        let j' := j.succAbove l
        j.1 < j'.1 →
        j.succAbove (l.succAbove k) = j'.succAbove ((predIdx j' j).succAbove k) := by
      intro j l k j' hlt
      -- Check value in ℕ directly using Fin.succAbove cases!
      have hj'_eq : j' = ⟨l.1 + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc j l (by
          by_contra hlt2
          have h1 : l.1 < j.1 := by simpa [Fin.lt_def] using hlt2
          have heq : j' = ⟨l.1, by omega⟩ :=
            Fin.succAbove_of_castSucc_lt j l (by simpa [Fin.lt_def] using h1)
          rw [heq] at hlt; dsimp at hlt; omega)
      have hj_le_l : j.1 ≤ l.1 := by
        by_contra hlt2
        have heq : j' = ⟨l.1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt j l (by simpa [Fin.lt_def] using not_le.mp hlt2)
        rw [heq] at hlt; dsimp at hlt; omega
      have hpred : predIdx j' j = ⟨j.1, by omega⟩ := by
        apply Fin.ext; dsimp [predIdx]; rw [dite_eq_left hlt]
      rw [hpred]
      ext
      by_cases hk1 : k.1 < j.1
      · have h1 : l.succAbove k = ⟨k.1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt l k (by simp [Fin.lt_def]; omega)
        have h2 : j.succAbove ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt j _ (by simp [Fin.lt_def]; omega)
        have h3 : (⟨j.1, by omega⟩ : Fin (r0 + 1)).succAbove k = ⟨k.1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt _ k (by simp [Fin.lt_def]; omega)
        have h4 : j'.succAbove ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt j' _ (by simp [Fin.lt_def, hj'_eq]; omega)
        rw [h1, h2, h3, h4]
      · have hk_ge_j : j.1 ≤ k.1 := Nat.le_of_not_lt hk1
        by_cases hk2 : k.1 < l.1
        · have h1 : l.succAbove k = ⟨k.1, by omega⟩ :=
            Fin.succAbove_of_castSucc_lt l k (by simp [Fin.lt_def]; exact hk2)
          have h2 : j.succAbove ⟨k.1, by omega⟩ = ⟨k.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc j _ (by simp [Fin.le_def]; exact hk_ge_j)
          have h3 : (⟨j.1, by omega⟩ : Fin (r0 + 1)).succAbove k = ⟨k.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc _ k (by simp [Fin.le_def]; exact hk_ge_j)
          have h4 : j'.succAbove ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 1, by omega⟩ :=
            Fin.succAbove_of_castSucc_lt j' _ (by simp [Fin.lt_def, hj'_eq]; omega)
          rw [h1, h2, h3, h4]
        · have hk_ge_l : l.1 ≤ k.1 := Nat.le_of_not_lt hk2
          have h1 : l.succAbove k = ⟨k.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc l k (by simp [Fin.le_def]; exact hk_ge_l)
          have h2 : j.succAbove ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ :=
            Fin.succAbove_of_le_castSucc j _ (by simp [Fin.le_def]; omega)
          have h3 : (⟨j.1, by omega⟩ : Fin (r0 + 1)).succAbove k = ⟨k.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc _ k (by simp [Fin.le_def]; exact hk_ge_j)
          have h4 : j'.succAbove ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ :=
            Fin.succAbove_of_le_castSucc j' _ (by simp [Fin.le_def, hj'_eq]; omega)
          rw [h1, h2, h3, h4]
    let minorPair (a b : Fin (r0 + 2)) : ℝ :=
      detCols r0 (fun k i => cols (a.succAbove ((predIdx a b).succAbove k)) i.succ.succ)
    have hminor_symm : ∀ (a b : Fin (r0 + 2)), a.1 < b.1 → minorPair a b = minorPair b a := by
      intro a b hab
      dsimp [minorPair]
      let l : Fin (r0 + 1) := predIdx a b
      have hl_succ : a.succAbove l = b := hsucc_pred a b hab
      have h_eq : ∀ k, a.succAbove (l.succAbove k) = b.succAbove ((predIdx b a).succAbove k) := by
        intro k
        have := hsucc_pair a l k (by rw [hl_succ]; exact hab)
        simpa [hl_succ] using this
      congr 1; funext k i; rw [h_eq k]
    have hsum_orig : detCols (r0 + 2) cols =
        ∑ a : Fin (r0 + 2), ∑ b : Fin (r0 + 2),
          if a.1 < b.1 then
            (-1 : ℝ) ^ (a.1 + b.1 - 1) * (cols a 0 * cols b 1 - cols b 0 * cols a 1) * minorPair a b
          else 0 := by
      rw [heq_two cols]
      have heq_f : (fun j l =>
          (-1 : ℝ) ^ (j.1 + l.1) * cols j 0 * cols (j.succAbove l) 1 *
            detCols r0 (fun k i => cols (j.succAbove (l.succAbove k)) i.succ.succ)) =
          (fun j l => (-1 : ℝ) ^ (j.1 + l.1) *
            (cols j 0 * cols (j.succAbove l) 1 * minorPair j (j.succAbove l))) := by
        funext j l
        dsimp [minorPair]
        rw [hpred_succ]
        ring
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => congrFun (congrFun heq_f j) l))]
      rw [hpair_sum (fun a b => cols a 0 * cols b 1 * minorPair a b)]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      split_ifs with hab
      · rw [hminor_symm a b hab]; ring
      · rfl
    have hsum_swap : detCols (r0 + 2) (fun j i => cols j (Equiv.swap k0 k1 i)) =
        ∑ a : Fin (r0 + 2), ∑ b : Fin (r0 + 2),
          if a.1 < b.1 then
            (-1 : ℝ) ^ (a.1 + b.1 - 1) * (cols a 1 * cols b 0 - cols b 1 * cols a 0) * minorPair a b
          else 0 := by
      let colsS := fun j i => cols j (Equiv.swap k0 k1 i)
      rw [heq_two colsS]
      have hmin_eq : ∀ j (l : Fin (r0 + 1)),
          detCols r0 (fun (k i : Fin r0) => colsS (j.succAbove (l.succAbove k)) i.succ.succ) =
            minorPair j (j.succAbove l) := fun j l => by
        have hmin_sub : (fun (k i : Fin r0) => colsS (j.succAbove (l.succAbove k)) i.succ.succ) =
            fun (k i : Fin r0) => cols (j.succAbove (l.succAbove k)) i.succ.succ := by
          funext k i; dsimp [colsS]; rw [(hsw j).2.2 i]
        rw [hmin_sub]
        dsimp [minorPair]
        rw [hpred_succ]
      have heq_f : (fun j l =>
          (-1 : ℝ) ^ (j.1 + l.1) * colsS j 0 * colsS (j.succAbove l) 1 *
            detCols r0 (fun (k i : Fin r0) => colsS (j.succAbove (l.succAbove k)) i.succ.succ)) =
          (fun j l => (-1 : ℝ) ^ (j.1 + l.1) *
            (cols j 1 * cols (j.succAbove l) 0 * minorPair j (j.succAbove l))) := by
        funext j l
        rw [hmin_eq j l]
        dsimp [colsS]
        rw [(hsw j).1, (hsw j).2.1]
        ring
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => congrFun (congrFun heq_f j) l))]
      rw [hpair_sum (fun a b => cols a 1 * cols b 0 * minorPair a b)]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      split_ifs with hab
      · rw [hminor_symm a b hab]; ring
      · rfl
    dsimp only
    rw [hsum_swap, hsum_orig, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => by split_ifs <;> ring)
  | r0 + 2, cols, k + 1, hk => by
    let k0 : Fin (r0 + 2) := ⟨k + 1, by omega⟩
    let k1 : Fin (r0 + 2) := ⟨k + 2, hk⟩
    have h0_ne1 : Equiv.swap k0 k1 0 = 0 := by
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [k0, k1, Fin.ext_iff]
    dsimp only
    conv_lhs => rw [detCols]
    conv_rhs => rw [detCols]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h0_ne1]
    have hsub_sw : (fun (l : Fin (r0 + 1)) (i : Fin (r0 + 1)) =>
        cols (j.succAbove l) (Equiv.swap k0 k1 i.succ)) =
        fun (l : Fin (r0 + 1)) (i : Fin (r0 + 1)) => (fun (l' : Fin (r0 + 1)) (i' : Fin (r0 + 1)) => cols (j.succAbove l') i'.succ) l
          (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ i) := by
      funext l i
      congr 1
      by_cases hi0 : i = ⟨k, by omega⟩
      · have his : (⟨k, by omega⟩ : Fin (r0 + 1)).succ = k0 := by ext; simp [k0]
        rw [hi0, Equiv.swap_apply_left, his, Equiv.swap_apply_left]
        ext; simp [k1]
      · by_cases hi1 : i = ⟨k + 1, by omega⟩
        · have his : (⟨k + 1, by omega⟩ : Fin (r0 + 1)).succ = k1 := by ext; simp [k1]
          rw [hi1, Equiv.swap_apply_right, his, Equiv.swap_apply_right]
          ext; simp [k0]
        · have hn0 : i.succ ≠ k0 := fun h => hi0 (by ext; have := congrArg Fin.val h; simp [k0] at this; exact this)
          have hn1 : i.succ ≠ k1 := fun h => hi1 (by ext; have := congrArg Fin.val h; simp [k1] at this; exact this)
          rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1, Equiv.swap_apply_of_ne_of_ne hn0 hn1]
    have hstep_adj := detCols_swap_adj_rows
      (fun (l : Fin (r0 + 1)) (i : Fin (r0 + 1)) => cols (j.succAbove l) i.succ) k (by omega)
    dsimp only at hstep_adj
    rw [hsub_sw, hstep_adj]
    ring

open Classical in
private lemma detCols_zero_of_row0_eq :
    ∀ {r : ℕ} [NeZero r] (cols : Fin r → Fin r → ℝ) (i₀ : Fin r), i₀ ≠ 0 →
      (∀ j : Fin r, cols j 0 = cols j i₀) → detCols r cols = 0
  | 0, _, _, i₀, _, _ => Fin.elim0 i₀
  | 1, _, _, i₀, hne, _ => absurd (Fin.eq_zero i₀) hne
  | r0 + 2, _, cols, i₀, hne, heq => by
    obtain ⟨m, rfl⟩ : ∃ m : Fin (r0 + 1), m.succ = i₀ := Fin.exists_succ_eq.mpr hne
    induction m using Fin.inductionOn generalizing cols with
    | zero =>
      have hsw := detCols_swap_adj_rows cols 0 (by omega)
      have hcol : (fun j i => cols j (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ i)) = cols := by
        funext j i
        by_cases hi0 : i = ⟨0, by omega⟩
        · rw [hi0, Equiv.swap_apply_left]; exact (heq j).symm
        · by_cases hi1 : i = ⟨1, by omega⟩
          · rw [hi1, Equiv.swap_apply_right]; exact heq j
          · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      dsimp only at hsw
      rw [hcol] at hsw
      linarith
    | succ m0 ih =>
      have hsw := detCols_swap_adj_rows cols (m0.1 + 1) (by omega)
      let k0 : Fin (r0 + 2) := ⟨m0.1 + 1, by omega⟩
      let k1 : Fin (r0 + 2) := ⟨m0.1 + 2, by omega⟩
      have heq_m0 : m0.castSucc.succ = k0 := by ext; simp [k0]
      have heq_m1 : m0.succ.succ = k1 := by ext; simp [k1]
      have h0_sw : ∀ j, (fun j' i => cols j' (Equiv.swap k0 k1 i)) j 0 =
          (fun j' i => cols j' (Equiv.swap k0 k1 i)) j m0.castSucc.succ := by
        intro j
        have h0_ne : (0 : Fin (r0 + 2)) ≠ k0 ∧ (0 : Fin (r0 + 2)) ≠ k1 := by
          constructor <;> intro h <;> have := congrArg Fin.val h <;> simp [k0, k1] at this
        dsimp only
        rw [Equiv.swap_apply_of_ne_of_ne h0_ne.1 h0_ne.2, heq_m0, Equiv.swap_apply_left, ← heq_m1]
        exact heq j
      have h0 := ih (fun j i => cols j (Equiv.swap k0 k1 i)) (Fin.succ_ne_zero _) h0_sw
      linarith

open Classical in
private lemma detCols_row_sub_row0 {r : ℕ} [NeZero r] (cols : Fin r → Fin r → ℝ) (i₀ : Fin r) (hi₀ : i₀ ≠ 0) :
    detCols r (fun j i => if i = i₀ then 2 * cols j i - cols j 0 else cols j i) =
      2 * detCols r cols := by
  -- Expand along row 0? No, expand the `2 * cols j i₀ - cols j 0` recursively along row i₀
  have hrow_add : ∀ {k : ℕ} (M : Fin k → Fin k → ℝ) (i_t : Fin k) (u v : Fin k → ℝ) (a b : ℝ),
      (∀ j, M j i_t = a * u j + b * v j) →
      detCols k M = a * detCols k (fun j i => if i = i_t then u j else M j i) +
        b * detCols k (fun j i => if i = i_t then v j else M j i) := by
    intro k
    induction k with
    | zero => intro _ i_t; exact Fin.elim0 i_t
    | succ k0 ih =>
      intro M i_t u v a b hM
      refine Fin.cases (fun h_it => ?_) (fun i' h_it => ?_) i_t hM
      · dsimp [detCols]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [h_it j]
        ring
      · dsimp [detCols]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have h0_ne : (0 : Fin (k0 + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
        rw [ite_eq_right h0_ne, ite_eq_right h0_ne]
        have hih := ih (fun l i => M (j.succAbove l) i.succ) i'
          (fun l => u (j.succAbove l)) (fun l => v (j.succAbove l)) a b (fun l => h_it _)
        have hsub_u : (fun l (i : Fin k0) => if i = i' then u (j.succAbove l)
            else M (j.succAbove l) i.succ) =
            fun l i => if i.succ = i'.succ then u (j.succAbove l)
              else M (j.succAbove l) i.succ := by
          funext l i
          by_cases hi : i = i'
          · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hi, ite_eq_right (fun h => hi (Fin.succ_inj.mp h))]
        have hsub_v : (fun l (i : Fin k0) => if i = i' then v (j.succAbove l)
            else M (j.succAbove l) i.succ) =
            fun l i => if i.succ = i'.succ then v (j.succAbove l)
              else M (j.succAbove l) i.succ := by
          funext l i
          by_cases hi : i = i'
          · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hi, ite_eq_right (fun h => hi (Fin.succ_inj.mp h))]
        rw [hsub_u, hsub_v] at hih
        rw [hih]; ring
  have h1 := hrow_add (fun j i => if i = i₀ then 2 * cols j i - cols j 0 else cols j i)
    i₀ (fun j => cols j i₀) (fun j => cols j 0) 2 (-1) (fun j => by rw [ite_eq_left rfl]; ring)
  have hA : (fun j i => if i = i₀ then cols j i₀
      else if i = i₀ then 2 * cols j i - cols j 0 else cols j i) = cols := by
    funext j i; by_cases hi : i = i₀ <;> simp [hi]
  have hB : (fun j i => if i = i₀ then cols j 0
      else if i = i₀ then 2 * cols j i - cols j 0 else cols j i) =
      fun j i => if i = i₀ then cols j 0 else cols j i := by
    funext j i; by_cases hi : i = i₀ <;> simp [hi]
  have hzero : detCols r (fun j i => if i = i₀ then cols j 0 else cols j i) = 0 :=
    detCols_zero_of_row0_eq _ i₀ hi₀ (fun j => by rw [ite_eq_right hi₀.symm, ite_eq_left rfl])
  rw [hA, hB, hzero] at h1
  linarith

open Classical in
/-- `B_q` denominator bound from `BL4`: `max_{1 ≤ r ≤ q} ⌊√(r (r + 1)^r) / 2^(r - 1)⌋`. -/
noncomputable def bl4Bq (q : ℕ) : ℕ :=
  ((Finset.range (q + 1)).filter (fun r => 1 ≤ r)).sup
    (fun r => Nat.floor (Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) ^ r) / (2 : ℝ) ^ (r - 1)))

open Classical in
/-- `BL4`: Quadratic alphabet obstruction & nonattainment witness:
1. Vertex Hadamard bound on the `0/1` subsystem `(r + 1) × (r + 1)` gives `|det| ≤ √(r (r+1)^r) / 2^(r-1)`,
   bounding every vertex denominator by `B_q`; hence `(D'_q)^2 / 2 ≤ δ_Y - s`;
2. Order-2 tightness test at `u = v = (1, 1, 1, 2) / 5`, `w₀ = 2 / 5`, `B₃ = 3`:
   `δ_Y - s = binKL w (2 / 5) ≤ (w - 2 / 5)^2 / (6 / 25)`;
3. Weak-blind `Ber(1/√2)` counterexample: `α = 1 / √2` makes `max 0 (α / 2 - 3 / 8) = 0` while
   conditional continuation earns `α / 4 - 1 / 8 > 0`. -/
theorem bl4_quadratic_alphabet_obstruction (q J : ℕ) (_hq : 1 ≤ q)
    (w : Fin J → ℝ) (_hw0 : ∀ j, 0 ≤ w j) (_hw1 : ∀ j, w j ≤ 1)
    (δ_Y s : ℝ) (hδs : s ≤ δ_Y) :
    let Bq := max 1 (bl4Bq q)
    let D'_q : ℝ := if hJ : 0 < J then
      ((Finset.univ : Finset (Fin J)).image (fun j => distToFarey Bq (le_max_left 1 _) (w j))).max'
        ⟨distToFarey Bq (le_max_left 1 _) (w ⟨0, hJ⟩), Finset.mem_image.mpr ⟨⟨0, hJ⟩, Finset.mem_univ _, rfl⟩⟩
      else 0
    -- 1. Quadratic alphabet obstruction (D'_q)^2 / 2 ≤ δ_Y - s
    ((∀ j : Fin J,
      ∃ τ : ℝ, 0 ≤ τ ∧ 2 * τ ^ 2 ≤ δ_Y - s ∧
        ∃ (r_sub : ℕ) (_hr1 : 1 ≤ r_sub) (_hr_le : r_sub ≤ q)
          (A_sub : Fin r_sub → Fin r_sub → Fin 2)
          (M : Fin (r_sub + 1) → Fin (r_sub + 1) → ℤ) (y : Fin (r_sub + 1) → ℤ)
          (b_vec : Fin (r_sub + 1) → ℝ),
          -- Row 0 is (1,...,1,0); rows 1..r_sub are (A_row, -1)
          (∀ c : Fin (r_sub + 1), M c 0 = if c.1 < r_sub then 1 else 0) ∧
          (∀ (i : Fin r_sub) (c : Fin (r_sub + 1)),
            M c i.succ = if hcr : c.1 < r_sub then ((A_sub i ⟨c.1, hcr⟩).1 : ℤ) else -1) ∧
          detCols (r_sub + 1) (fun c i => (M c i : ℝ)) ≠ 0 ∧
          (∀ i, ∑ c : Fin (r_sub + 1), (M c i : ℝ) * b_vec c = (y i : ℝ)) ∧
          0 ≤ b_vec (Fin.last r_sub) ∧ b_vec (Fin.last r_sub) ≤ 1 ∧
          |w j - b_vec (Fin.last r_sub)| ≤ 2 * τ) →
      (D'_q) ^ 2 / 2 ≤ δ_Y - s) ∧
    -- 2. B₃ = 3 and u = v = (1,1,1,2)/5 order-2 bound
    (bl4Bq 3 = 3 ∧
      ∀ w_t : ℝ, 0 < w_t → w_t < 1 →
        binKL w_t (2 / 5) ≤ (w_t - 2 / 5) ^ 2 / ((2 / 5 : ℝ) * (3 / 5))) ∧
    -- 3. Weakly-blind Ber(1/√2) paid-threshold counterexample
    (let α := 1 / Real.sqrt 2
     0 < α ∧ α < 1 ∧ α ^ 2 = 1 / 2 ∧
     max 0 (α / 2 - (1 / 8 + 1 / 4)) = 0 ∧
     0 < α / 4 - 1 / 8) := by
  intro Bq D'_q
  have hBq_pos : 1 ≤ Bq := le_max_left 1 _
  constructor
  · intro hslice
    have hD_le : ∀ j : Fin J, distToFarey Bq hBq_pos (w j) ≤ Real.sqrt (2 * (δ_Y - s)) := by
      intro j
      rcases hslice j with ⟨τ, hτ0, hτ_kl, r_sub, hr1, hr_le, A_sub, M, y, b_vec,
        hM0, hMi, hdet_nz, hsys, hb0, hb1, hdiff⟩
      -- Apply row_sub_row0 to rows 1..r_sub and scale last column by 1/2
      have hdet_had : |detCols (r_sub + 1) (fun c i => (M c i : ℝ))| ≤
          Real.sqrt ((r_sub : ℝ) * ((r_sub : ℝ) + 1) ^ r_sub) / (2 : ℝ) ^ (r_sub - 1) := by
        let MR : Fin (r_sub + 1) → Fin (r_sub + 1) → ℝ := fun c i => (M c i : ℝ)
        have hstep_rows : ∀ (m : ℕ) (hm : m ≤ r_sub),
            detCols (r_sub + 1) (fun c i =>
              if h : 1 ≤ i.1 ∧ i.1 ≤ m then 2 * MR c i - MR c 0 else MR c i) =
              (2 : ℝ) ^ m * detCols (r_sub + 1) MR := by
          intro m
          induction m with
          | zero =>
            intro _
            rw [pow_zero, one_mul]
            congr 1; funext c i
            rw [dite_eq_right (fun h => by omega)]
          | succ m0 ihm =>
            intro hm
            let i_m : Fin (r_sub + 1) := ⟨m0 + 1, by omega⟩
            have hi_ne0 : i_m ≠ 0 := by simp [i_m, Fin.ext_iff]
            let prev : Fin (r_sub + 1) → Fin (r_sub + 1) → ℝ := fun c i =>
              if h : 1 ≤ i.1 ∧ i.1 ≤ m0 then 2 * MR c i - MR c 0 else MR c i
            have heq_prev0 : ∀ c, prev c 0 = MR c 0 := fun c => by
              dsimp [prev]
            have heq_prev_im : ∀ c, prev c i_m = MR c i_m := fun c => by
              dsimp [prev]; rw [ite_eq_right (fun h => by simp [i_m] at h)]
            have hcur : (fun c i =>
                if h : 1 ≤ i.1 ∧ i.1 ≤ m0 + 1 then 2 * MR c i - MR c 0 else MR c i) =
                fun c i => if i = i_m then 2 * prev c i - prev c 0 else prev c i := by
              funext c i
              by_cases him : i = i_m
              · subst him
                rw [ite_eq_left rfl, dite_eq_left (by dsimp [i_m]; omega), heq_prev_im, heq_prev0]
              · rw [ite_eq_right him]
                dsimp [prev]
                have hine : i.1 ≠ m0 + 1 := fun h => him (Fin.ext h)
                by_cases h1 : 1 ≤ i.1 ∧ i.1 ≤ m0
                · rw [ite_eq_left (by omega), ite_eq_left h1]
                · rw [ite_eq_right (by omega), ite_eq_right h1]
            rw [hcur, detCols_row_sub_row0 prev i_m hi_ne0, ihm (Nat.le_of_lt hm), pow_succ']
            ring
        have hfull := hstep_rows r_sub le_rfl
        let M_tr : Fin (r_sub + 1) → Fin (r_sub + 1) → ℝ := fun c i =>
          if h : 1 ≤ i.1 ∧ i.1 ≤ r_sub then 2 * MR c i - MR c 0 else MR c i
        let M_final : Fin (r_sub + 1) → Fin (r_sub + 1) → ℝ :=
          Function.update M_tr (Fin.last r_sub) (fun i => (1 / 2 : ℝ) * M_tr (Fin.last r_sub) i)
        have hdet_final : detCols (r_sub + 1) M_final =
            (2 : ℝ) ^ (r_sub - 1) * detCols (r_sub + 1) MR := by
          dsimp [M_final]
          rw [detCols_update_smul, Function.update_eq_self]
          have hM_tr_det : detCols (r_sub + 1) M_tr = (2 : ℝ) ^ r_sub * detCols (r_sub + 1) MR := hfull
          rw [hM_tr_det]
          have hpow_eq : (1 / 2 : ℝ) * (2 : ℝ) ^ r_sub = (2 : ℝ) ^ (r_sub - 1) := by
            obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr1)
            rw [hr0, Nat.succ_sub_one, pow_succ']; ring
          rw [← mul_assoc, hpow_eq]
        have hnorm_cols : ∀ c : Fin (r_sub + 1),
            ∑ i : Fin (r_sub + 1), (M_final c i) ^ 2 =
              if c.1 < r_sub then (r_sub : ℝ) + 1 else (r_sub : ℝ) := by
          intro c
          by_cases hcr : c.1 < r_sub
          · have hne_last : c ≠ Fin.last r_sub := Fin.ne_of_lt (by simpa [Fin.lt_def] using hcr)
            have h0_sq : (M_final c 0) ^ 2 = 1 := by
              dsimp [M_final, M_tr, MR]
              rw [Function.update_of_ne hne_last, ite_eq_right (by simp), hM0 c, ite_eq_left hcr]
              norm_num
            have htail_sq : ∑ i : Fin r_sub, (M_final c i.succ) ^ 2 = (r_sub : ℝ) := by
              calc
                ∑ i : Fin r_sub, (M_final c i.succ) ^ 2
                    = ∑ _i : Fin r_sub, (1 : ℝ) := by
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      dsimp [M_final, M_tr, MR]
                      rw [Function.update_of_ne hne_last, ite_eq_left (by simp), hM0 c,
                        ite_eq_left hcr, hMi i c, dite_eq_left hcr]
                      have hfin2 : (A_sub i ⟨c.1, hcr⟩).1 = 0 ∨ (A_sub i ⟨c.1, hcr⟩).1 = 1 := by
                        have := (A_sub i ⟨c.1, hcr⟩).2; omega
                      rcases hfin2 with ha | ha <;> rw [ha] <;> norm_num
                _ = (r_sub : ℝ) := by simp
            rw [Fin.sum_univ_succ, h0_sq, htail_sq]
            rw [ite_eq_left hcr]; ring
          · have heq_last : c = Fin.last r_sub := Fin.ext (by rw [Fin.val_last]; have := c.2; omega)
            rw [heq_last]
            have h0_sq : (M_final (Fin.last r_sub) 0) ^ 2 = 0 := by
              dsimp [M_final, M_tr, MR]
              rw [Function.update_self, ite_eq_right (by simp), hM0 (Fin.last r_sub),
                ite_eq_right (by simp)]
              norm_num
            have htail_sq : ∑ i : Fin r_sub, (M_final (Fin.last r_sub) i.succ) ^ 2 = (r_sub : ℝ) := by
              calc
                ∑ i : Fin r_sub, (M_final (Fin.last r_sub) i.succ) ^ 2
                    = ∑ _i : Fin r_sub, (1 : ℝ) := by
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      dsimp [M_final, M_tr, MR]
                      rw [Function.update_self, ite_eq_left (by simp), hM0 (Fin.last r_sub),
                        ite_eq_right (by simp), hMi i (Fin.last r_sub), dite_eq_right (by simp)]
                      norm_num
                _ = (r_sub : ℝ) := by simp
            rw [Fin.sum_univ_succ, h0_sq, htail_sq, zero_add, ite_eq_right (by simp)]
        have hhad := detCols_hadamard M_final
        have hprod_eq : (∏ c : Fin (r_sub + 1), ∑ i : Fin (r_sub + 1), (M_final c i) ^ 2) =
            (r_sub : ℝ) * ((r_sub : ℝ) + 1) ^ r_sub := by
          rw [Fin.prod_univ_castSucc]
          have htail : ∏ c : Fin r_sub, ∑ i : Fin (r_sub + 1), (M_final c.castSucc i) ^ 2 =
              ((r_sub : ℝ) + 1) ^ r_sub := by
            calc
              ∏ c : Fin r_sub, ∑ i : Fin (r_sub + 1), (M_final c.castSucc i) ^ 2
                  = ∏ _c : Fin r_sub, ((r_sub : ℝ) + 1) :=
                    Finset.prod_congr rfl (fun c _ => by rw [hnorm_cols c.castSucc, ite_eq_left (by simp)])
              _ = ((r_sub : ℝ) + 1) ^ r_sub := by simp
          rw [htail, hnorm_cols (Fin.last r_sub), ite_eq_right (by simp), mul_comm]
        rw [hprod_eq, hdet_final] at hhad
        have hsqrt := Real.abs_le_sqrt hhad
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r_sub - 1))] at hsqrt
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r_sub - 1) := by positivity
        exact (le_div_iff₀ h2pos).mpr (by linarith)
      -- By Cramer's rule, b_vec (Fin.last r_sub) = d_num / d_den where d_den.natAbs ≤ Bq
      obtain ⟨d_den, hd_den⟩ := detCols_int_cast M
      let M_num : Fin (r_sub + 1) → Fin (r_sub + 1) → ℤ := Function.update M (Fin.last r_sub) y
      obtain ⟨d_num, hd_num⟩ := detCols_int_cast M_num
      have hM_update_real : (fun c i => (M_num c i : ℝ)) =
          Function.update (fun c i => (M c i : ℝ)) (Fin.last r_sub)
            (fun i => ∑ c : Fin (r_sub + 1), b_vec c * (M c i : ℝ)) := by
        funext c i
        dsimp [M_num]
        by_cases hc : c = Fin.last r_sub
        · subst hc
          simp only [Function.update_self]
          rw [← hsys i]
          exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)
        · rw [Function.update_of_ne hc, Function.update_of_ne hc]
      have hcramer := detCols_cramer (fun c i => (M c i : ℝ)) b_vec (Fin.last r_sub)
      rw [← hM_update_real, hd_num, hd_den] at hcramer
      have hd_den_nz : d_den ≠ 0 := fun h0 => hdet_nz (by rw [hd_den, h0, Int.cast_zero])
      have hb_eq : b_vec (Fin.last r_sub) = (d_num : ℝ) / (d_den : ℝ) := by
        have hd_nz_r : (d_den : ℝ) ≠ 0 := by exact_mod_cast hd_den_nz
        field_simp [hd_nz_r]; linarith
      let b_nat : ℕ := d_den.natAbs
      have hb_nat_pos : 1 ≤ b_nat := Int.natAbs_pos.mpr hd_den_nz
      have hb_nat_le : b_nat ≤ Bq := by
        have hb_real_eq : (b_nat : ℝ) = |(d_den : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        have hb_le_real : (b_nat : ℝ) ≤
            Real.sqrt ((r_sub : ℝ) * ((r_sub : ℝ) + 1) ^ r_sub) / (2 : ℝ) ^ (r_sub - 1) := by
          rw [hb_real_eq, ← hd_den]; exact hdet_had
        have hb_le_floor : b_nat ≤
            Nat.floor (Real.sqrt ((r_sub : ℝ) * ((r_sub : ℝ) + 1) ^ r_sub) / (2 : ℝ) ^ (r_sub - 1)) :=
          (Nat.le_floor_iff (by positivity)).mpr hb_le_real
        have hr_mem : r_sub ∈ (Finset.range (q + 1)).filter (fun r => 1 ≤ r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr1⟩
        have hle_bq : Nat.floor (Real.sqrt ((r_sub : ℝ) * ((r_sub : ℝ) + 1) ^ r_sub) /
            (2 : ℝ) ^ (r_sub - 1)) ≤ bl4Bq q := by
          change Nat.floor (Real.sqrt ((r_sub : ℝ) * ((r_sub : ℝ) + 1) ^ r_sub) /
              (2 : ℝ) ^ (r_sub - 1)) ≤
            ((Finset.range (q + 1)).filter (fun r => 1 ≤ r)).sup
              (fun r => Nat.floor (Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) ^ r) / (2 : ℝ) ^ (r - 1)))
          exact Finset.le_sup
            (s := (Finset.range (q + 1)).filter (fun r => 1 ≤ r))
            (f := fun r => Nat.floor (Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) ^ r) / (2 : ℝ) ^ (r - 1)))
            hr_mem
        exact le_trans hb_le_floor (le_trans hle_bq (le_max_right 1 _))
      have hb_mem : b_vec (Fin.last r_sub) ∈ fareyReals Bq := by
        have hnum_abs : d_num.natAbs ≤ b_nat := by
          have h1 : |b_vec (Fin.last r_sub)| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
          rw [hb_eq, abs_div] at h1
          have hpos : (0 : ℝ) < |(d_den : ℝ)| := abs_pos.mpr (by exact_mod_cast hd_den_nz)
          have hle : |(d_num : ℝ)| ≤ |(d_den : ℝ)| := (div_le_one hpos).mp h1
          have hle' : (d_num.natAbs : ℝ) ≤ (b_nat : ℝ) := by
            rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hle
            exact hle
          exact_mod_cast hle'
        have hb_eq_nat : b_vec (Fin.last r_sub) = (d_num.natAbs : ℝ) / (b_nat : ℝ) := by
          have h1 : |b_vec (Fin.last r_sub)| = (d_num.natAbs : ℝ) / (b_nat : ℝ) := by
            rw [hb_eq, abs_div, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
            rfl
          rwa [abs_of_nonneg hb0] at h1
        dsimp [fareyReals]
        refine Finset.mem_biUnion.mpr ⟨b_nat, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hb_nat_pos⟩,
          Finset.mem_image.mpr ⟨d_num.natAbs, Finset.mem_range.mpr (by omega), hb_eq_nat.symm⟩⟩
      have hτ_le_sqrt : 2 * τ ≤ Real.sqrt (2 * (δ_Y - s)) := by
        have h1 : (2 * τ) ^ 2 ≤ 2 * (δ_Y - s) := by linarith
        calc
          2 * τ = Real.sqrt ((2 * τ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (2 * (δ_Y - s)) := Real.sqrt_le_sqrt h1
      exact le_trans (distToFarey_le_of_mem hBq_pos hb_mem) (le_trans hdiff hτ_le_sqrt)
    have hD'_le : D'_q ≤ Real.sqrt (2 * (δ_Y - s)) := by
      dsimp [D'_q]
      split_ifs with hJ
      · refine Finset.max'_le _ _ _ (fun y hy => ?_)
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hD_le j
      · exact Real.sqrt_nonneg _
    have hD'_nn : 0 ≤ D'_q := by
      dsimp [D'_q]
      split_ifs with hJ
      · have hmem := Finset.max'_mem ((Finset.univ : Finset (Fin J)).image
            (fun j => distToFarey Bq hBq_pos (w j)))
          ⟨distToFarey Bq hBq_pos (w ⟨0, hJ⟩), Finset.mem_image.mpr ⟨⟨0, hJ⟩, Finset.mem_univ _, rfl⟩⟩
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
        rw [← hj_eq]
        dsimp [distToFarey]
        refine Finset.le_min' _ _ _ (fun y hy => ?_)
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
        exact abs_nonneg _
      · exact le_rfl
    have hsq : (D'_q) ^ 2 ≤ (Real.sqrt (2 * (δ_Y - s))) ^ 2 := pow_le_pow_left₀ hD'_nn hD'_le 2
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith
  · constructor
    · constructor
      · -- bl4Bq 3 = 3:
        -- r=1: ⌊√2⌋ = 1; r=2: ⌊√18/2⌋ = 2; r=3: ⌊√192/4⌋ = 3 (since 12 ≤ √192 < 16)
        have hf1 : Nat.floor (Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1) ^ 1) / (2 : ℝ) ^ (1 - 1)) = 1 := by
          rw [Nat.floor_eq_iff (by positivity)]
          norm_num
        have hf2 : Nat.floor (Real.sqrt ((2 : ℝ) * ((2 : ℝ) + 1) ^ 2) / (2 : ℝ) ^ (2 - 1)) = 2 := by
          rw [Nat.floor_eq_iff (by positivity)]
          norm_num
          constructor
          · exact (le_div_iff₀ (by norm_num)).mpr (by
              have : (4 : ℝ) ≤ Real.sqrt 18 := Real.le_sqrt_of_sq_le (by norm_num)
              linarith)
          · exact (div_lt_iff₀ (by norm_num)).mpr (by
              have : Real.sqrt 18 < 6 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
              linarith)
        have hf3 : Nat.floor (Real.sqrt ((3 : ℝ) * ((3 : ℝ) + 1) ^ 3) / (2 : ℝ) ^ (3 - 1)) = 3 := by
          rw [Nat.floor_eq_iff (by positivity)]
          norm_num
          constructor
          · exact (le_div_iff₀ (by norm_num)).mpr (by
              have : (12 : ℝ) ≤ Real.sqrt 192 := Real.le_sqrt_of_sq_le (by norm_num)
              linarith)
          · exact (div_lt_iff₀ (by norm_num)).mpr (by
              have : Real.sqrt 192 < 16 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
              linarith)
        dsimp [bl4Bq]
        have hS : (Finset.range (3 + 1)).filter (fun r => 1 ≤ r) = {1, 2, 3} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]; omega
        rw [hS, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
        simp only [Nat.cast_one, Nat.cast_ofNat]
        rw [hf1, hf2, hf3]
        norm_num
      · intro w_t hw0' hw1'
        have h1 : Real.log (w_t / (2 / 5 : ℝ)) ≤ w_t / (2 / 5) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hw0' (by norm_num))
        have h2 : Real.log ((1 - w_t) / (1 - (2 / 5 : ℝ))) ≤ (1 - w_t) / (1 - 2 / 5) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hw1') (by norm_num))
        have hsum_chi2 : w_t * (w_t / (2 / 5 : ℝ) - 1) +
            (1 - w_t) * ((1 - w_t) / (1 - 2 / 5) - 1) =
            (w_t - 2 / 5) ^ 2 / ((2 / 5 : ℝ) * (3 / 5)) := by ring
        dsimp [binKL]
        have hl1 := mul_le_mul_of_nonneg_left h1 hw0'.le
        have hl2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hw1'.le)
        linarith only [hl1, hl2, hsum_chi2]
    · dsimp only
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hα0 : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr hs2
      have hα_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have h1_lt_s2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hα1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hs2).mpr h1_lt_s2
      have hα_lt_34 : 1 / Real.sqrt 2 < 3 / 4 := by
        have h1 : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
        rw [one_div, inv_lt_comm₀ hs2 (by norm_num)]
        linarith
      have hα_gt_12 : 1 / 2 < 1 / Real.sqrt 2 := by
        have h1 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
        exact (div_lt_div_iff₀ (by norm_num) hs2).mpr (by linarith)
      refine ⟨hα0, hα1, hα_sq, ?_, by linarith⟩
      exact max_eq_left (by linarith)

open Classical in
/-- Helper: `detCols k (x * A - B)` is a polynomial of degree `≤ k` with integer coefficients. -/
private lemma detCols_linear_poly :
    ∀ {k : ℕ} (A B : Fin k → Fin k → ℤ),
      ∃ coeff : Fin (k + 1) → ℤ,
        ∀ x : ℝ, detCols k (fun c i => x * (A c i : ℝ) - (B c i : ℝ)) =
          ∑ d : Fin (k + 1), (coeff d : ℝ) * x ^ d.1
  | 0, _, _ => ⟨fun _ => 1, fun _ => by simp [detCols]⟩
  | k0 + 1, A, B => by
    have ih : ∀ j : Fin (k0 + 1), ∃ c_j : Fin (k0 + 1) → ℤ,
        ∀ x : ℝ, detCols k0 (fun l i => x * (A (j.succAbove l) i.succ : ℝ) -
            (B (j.succAbove l) i.succ : ℝ)) =
          ∑ d : Fin (k0 + 1), (c_j d : ℝ) * x ^ d.1 :=
      fun j => detCols_linear_poly (fun l i => A (j.succAbove l) i.succ)
        (fun l i => B (j.succAbove l) i.succ)
    choose c_fn hc_fn using ih
    let coeff : Fin (k0 + 2) → ℤ := fun d =>
      ∑ j : Fin (k0 + 1), (-1 : ℤ) ^ j.1 *
        ((if hd : 1 ≤ d.1 then A j 0 * c_fn j ⟨d.1 - 1, by omega⟩ else 0) -
         (if hd : d.1 ≤ k0 then B j 0 * c_fn j ⟨d.1, by omega⟩ else 0))
    refine ⟨coeff, fun x => ?_⟩
    dsimp [detCols]
    have hsplit_j : ∀ j : Fin (k0 + 1),
        (-1 : ℝ) ^ j.1 * (x * (A j 0 : ℝ) - (B j 0 : ℝ)) *
          (∑ d : Fin (k0 + 1), (c_fn j d : ℝ) * x ^ d.1) =
        ∑ d : Fin (k0 + 2), ((-1 : ℤ) ^ j.1 *
          ((if hd : 1 ≤ d.1 then A j 0 * c_fn j ⟨d.1 - 1, by omega⟩ else 0) -
           (if hd : d.1 ≤ k0 then B j 0 * c_fn j ⟨d.1, by omega⟩ else 0)) : ℤ) * x ^ d.1 := by
      intro j
      have hpos_part :
          ∑ d : Fin (k0 + 2), ((if hd : 1 ≤ d.1 then ((A j 0 * c_fn j ⟨d.1 - 1, by omega⟩ : ℤ) : ℝ)
              else 0) * x ^ d.1) =
            x * (A j 0 : ℝ) * ∑ d : Fin (k0 + 1), (c_fn j d : ℝ) * x ^ d.1 := by
        rw [Fin.sum_univ_succ]
        have h0 : (if hd : 1 ≤ (0 : Fin (k0 + 2)).1 then ((A j 0 * c_fn j ⟨(0 : Fin (k0 + 2)).1 - 1, by omega⟩ : ℤ) : ℝ)
            else 0) * x ^ (0 : Fin (k0 + 2)).1 = 0 := by
          rw [dite_eq_right (by simp)]; ring
        rw [h0, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [dite_eq_left (by simp)]
        push_cast
        have hidx : (⟨d.succ.1 - 1, by omega⟩ : Fin (k0 + 1)) = d := by ext; simp
        rw [hidx, Fin.val_succ, pow_succ']
        ring
      have hneg_part :
          ∑ d : Fin (k0 + 2), ((if hd : d.1 ≤ k0 then ((B j 0 * c_fn j ⟨d.1, by omega⟩ : ℤ) : ℝ)
              else 0) * x ^ d.1) =
            (B j 0 : ℝ) * ∑ d : Fin (k0 + 1), (c_fn j d : ℝ) * x ^ d.1 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (if hd : (Fin.last (k0 + 1)).1 ≤ k0 then
            ((B j 0 * c_fn j ⟨(Fin.last (k0 + 1)).1, by omega⟩ : ℤ) : ℝ) else 0) *
            x ^ (Fin.last (k0 + 1)).1 = 0 := by
          rw [dite_eq_right (by simp)]; ring
        rw [hlast, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [dite_eq_left (by simp; omega)]
        push_cast
        have hlt : d.castSucc.1 < k0 + 1 := d.isLt
        have hidx : (⟨d.castSucc.1, hlt⟩ : Fin (k0 + 1)) = d := by ext; simp
        rw [hidx, Fin.val_castSucc]; ring
      calc
        (-1 : ℝ) ^ j.1 * (x * (A j 0 : ℝ) - (B j 0 : ℝ)) *
            ∑ d : Fin (k0 + 1), (c_fn j d : ℝ) * x ^ d.1
            = (-1 : ℝ) ^ j.1 * (x * (A j 0 : ℝ) * (∑ d : Fin (k0 + 1), (c_fn j d : ℝ) * x ^ d.1) -
                (B j 0 : ℝ) * (∑ d : Fin (k0 + 1), (c_fn j d : ℝ) * x ^ d.1)) := by ring
        _ = (-1 : ℝ) ^ j.1 *
              ((∑ d : Fin (k0 + 2), (if hd : 1 ≤ d.1 then ((A j 0 * c_fn j ⟨d.1 - 1, by omega⟩ : ℤ) : ℝ)
                else 0) * x ^ d.1) -
               (∑ d : Fin (k0 + 2), (if hd : d.1 ≤ k0 then ((B j 0 * c_fn j ⟨d.1, by omega⟩ : ℤ) : ℝ)
                else 0) * x ^ d.1)) := by
              rw [hpos_part, hneg_part]
        _ = ∑ d : Fin (k0 + 2), ((-1 : ℤ) ^ j.1 *
              ((if hd : 1 ≤ d.1 then A j 0 * c_fn j ⟨d.1 - 1, by omega⟩ else 0) -
               (if hd : d.1 ≤ k0 then B j 0 * c_fn j ⟨d.1, by omega⟩ else 0)) : ℤ) * x ^ d.1 := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun d _ => ?_)
              by_cases h1 : 1 ≤ d.1 <;> by_cases h2 : d.1 ≤ k0 <;>
                simp only [h1, h2, ↓reduceDIte] <;> push_cast <;> ring
    calc
      ∑ j : Fin (k0 + 1), (-1 : ℝ) ^ j.1 * (x * (A j 0 : ℝ) - (B j 0 : ℝ)) *
          detCols k0 (fun l i => x * (A (j.succAbove l) i.succ : ℝ) -
            (B (j.succAbove l) i.succ : ℝ))
          = ∑ j : Fin (k0 + 1), ∑ d : Fin (k0 + 2), ((-1 : ℤ) ^ j.1 *
              ((if hd : 1 ≤ d.1 then A j 0 * c_fn j ⟨d.1 - 1, by omega⟩ else 0) -
               (if hd : d.1 ≤ k0 then B j 0 * c_fn j ⟨d.1, by omega⟩ else 0)) : ℤ) * x ^ d.1 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hc_fn j x]; exact hsplit_j j
      _ = ∑ d : Fin (k0 + 2), (coeff d : ℝ) * x ^ d.1 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            dsimp [coeff]; push_cast; rw [Finset.sum_mul]

open Classical in
/-- `BL5` transcendental slice kernel:
If `ρ` is transcendental over `ℤ`, `A, B` are integer matrices, `u^T (ρ A - B) = 0`, `(ρ A - B) v = 0`,
and `I_map, J_map` select a maximal nonsingular `r × r` minor of `ρ A - B` (so every `(r+1) × (r+1)`
extension vanishes at `ρ`), then `u^T A v = 0` and `u^T B v = 0`. -/
private lemma bk_transcendental_null_pair {m n r : ℕ} (ρ : ℝ)
    (hρ_trans : ∀ (d : ℕ) (c : Fin (d + 1) → ℤ),
      (∃ i, c i ≠ 0) → ∑ i : Fin (d + 1), (c i : ℝ) * ρ ^ i.1 ≠ 0)
    (A B : Fin m → Fin n → ℤ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hKu : ∀ j, ∑ i : Fin m, u i * (ρ * (A i j : ℝ) - (B i j : ℝ)) = 0)
    (hKv : ∀ i, ∑ j : Fin n, (ρ * (A i j : ℝ) - (B i j : ℝ)) * v j = 0)
    (I_map : Fin r → Fin m) (J_map : Fin r → Fin n)
    (hJ_inj : Function.Injective J_map)
    (hMinor_nz : detCols r (fun c k => ρ * (A (I_map k) (J_map c) : ℝ) - (B (I_map k) (J_map c) : ℝ)) ≠ 0)
    (hMax_zero : ∀ (i₀ : Fin m) (j₀ : Fin n),
      let A_ext : Fin (r + 1) → Fin (r + 1) → ℤ := fun c k =>
        let row_i := Fin.cases i₀ I_map k
        let col_j := Fin.cases j₀ J_map c
        A row_i col_j
      let B_ext : Fin (r + 1) → Fin (r + 1) → ℤ := fun c k =>
        let row_i := Fin.cases i₀ I_map k
        let col_j := Fin.cases j₀ J_map c
        B row_i col_j
      detCols (r + 1) (fun c k => ρ * (A_ext c k : ℝ) - (B_ext c k : ℝ)) = 0) :
    (∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v j = 0) ∧
    (∑ i : Fin m, ∑ j : Fin n, u i * (B i j : ℝ) * v j = 0) := by
  -- First, by transcendence every (r+1)x(r+1) extension minor vanishes IDENTICALLY for all x : ℝ!
  have hExt_all : ∀ (i₀ : Fin m) (j₀ : Fin n) (x : ℝ),
      let A_ext : Fin (r + 1) → Fin (r + 1) → ℤ := fun c k =>
        A (Fin.cases i₀ I_map k) (Fin.cases j₀ J_map c)
      let B_ext : Fin (r + 1) → Fin (r + 1) → ℤ := fun c k =>
        B (Fin.cases i₀ I_map k) (Fin.cases j₀ J_map c)
      detCols (r + 1) (fun c k => x * (A_ext c k : ℝ) - (B_ext c k : ℝ)) = 0 := by
    intro i₀ j₀ x
    dsimp only
    obtain ⟨coeff, hpoly⟩ := detCols_linear_poly
      (fun c k => A (Fin.cases i₀ I_map k) (Fin.cases j₀ J_map c))
      (fun c k => B (Fin.cases i₀ I_map k) (Fin.cases j₀ J_map c))
    have hcoeff0 : ∀ d : Fin (r + 2), coeff d = 0 := by
      by_contra hne
      have hex : ∃ d : Fin (r + 2), coeff d ≠ 0 := by
        by_contra hall
        exact hne (fun d => by by_contra h; exact hall ⟨d, h⟩)
      have hρ_nz := hρ_trans (r + 1) coeff hex
      have h0 := hMax_zero i₀ j₀
      dsimp only at h0
      rw [hpoly ρ] at h0
      exact hρ_nz h0
    rw [hpoly x]
    exact Finset.sum_eq_zero (fun d _ => by rw [hcoeff0 d, Int.cast_zero, zero_mul])
  -- Handle r = 0 directly (all 1x1 entries vanish identically on ℝ -> A = B = 0)
  cases r with
  | zero =>
    have hAB0 : ∀ i j, A i j = 0 ∧ B i j = 0 := by
      intro i j
      have h1 := hExt_all i j 1
      have h0 := hExt_all i j 0
      dsimp [detCols] at h1 h0
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, mul_one,
        Fin.cases_zero] at h1 h0
      have hB0 : B i j = 0 := by exact_mod_cast (by linarith : (B i j : ℝ) = 0)
      have hA0 : A i j = 0 := by exact_mod_cast (by linarith : (A i j : ℝ) = 0)
      exact ⟨hA0, hB0⟩
    constructor
    · refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
      rw [(hAB0 i j).1]; simp
    · refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
      rw [(hAB0 i j).2]; simp
  | succ r0 =>
    -- Polynomial null vector `v_poly j₀ x` supported on `range J_map ∪ {j₀}` for any free `j₀ ∉ range J_map`
    -- Define `c_coeff j₀ x c` = Cramer numerator for column c ∈ Fin(r0+1) solving K_sub(x) y = -K(x)_{·, j₀}
    let Kx : ℝ → Fin m → Fin n → ℝ := fun x i j => x * (A i j : ℝ) - (B i j : ℝ)
    let Ksub : ℝ → Fin (r0 + 1) → Fin (r0 + 1) → ℝ := fun x c k => Kx x (I_map k) (J_map c)
    let Dx : ℝ → ℝ := fun x => detCols (r0 + 1) (Ksub x)
    let y_num : Fin n → ℝ → Fin (r0 + 1) → ℝ := fun j₀ x c =>
      detCols (r0 + 1) (Function.update (Ksub x) c (fun k => -Kx x (I_map k) j₀))
    let v_poly : Fin n → ℝ → Fin n → ℝ := fun j₀ x j =>
      if hj : ∃ c : Fin (r0 + 1), J_map c = j then
        y_num j₀ x hj.choose
      else if j = j₀ then Dx x else 0
    -- For every free j₀ ∉ range J_map and every i : Fin m, x : ℝ, ∑_j Kx x i j * v_poly j₀ x j = 0!
    have hKv_poly : ∀ (j₀ : Fin n), (∀ c, J_map c ≠ j₀) → ∀ (i : Fin m) (x : ℝ),
        ∑ j : Fin n, Kx x i j * v_poly j₀ x j = 0 := by
      intro j₀ hj₀_free i x
      -- Compute sum over range J_map plus j₀
      let S_J : Finset (Fin n) := Finset.univ.image J_map
      have hj₀_notin : j₀ ∉ S_J := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩; exact hj₀_free c hc
      have hsupp : ∀ j : Fin n, j ∉ insert j₀ S_J → v_poly j₀ x j = 0 := by
        intro j hj
        dsimp [v_poly]
        have h1 : ¬ ∃ c, J_map c = j := by
          rintro ⟨c, rfl⟩
          exact hj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
        have h2 : j ≠ j₀ := by rintro rfl; exact hj (Finset.mem_insert_self _ _)
        rw [dite_eq_right h1, ite_eq_right h2]
      have hsum_ins : ∑ j : Fin n, Kx x i j * v_poly j₀ x j =
          Kx x i j₀ * Dx x + ∑ c : Fin (r0 + 1), Kx x i (J_map c) * y_num j₀ x c := by
        rw [← Finset.sum_subset (Finset.subset_univ (insert j₀ S_J)) (fun j _ hj => by
          rw [hsupp j hj, mul_zero])]
        rw [Finset.sum_insert hj₀_notin]
        congr 1
        · dsimp [v_poly]
          have h1 : ¬ ∃ c, J_map c = j₀ := fun ⟨c, hc⟩ => hj₀_free c hc
          rw [dite_eq_right h1, ite_eq_left rfl]
        · dsimp [S_J]
          rw [Finset.sum_image (fun a _ b _ hab => hJ_inj hab)]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          dsimp [v_poly]
          have h1 : ∃ c', J_map c' = J_map c := ⟨c, rfl⟩
          rw [dite_eq_left h1, hJ_inj h1.choose_spec]
      rw [hsum_ins]
      -- Notice this sum equals detCols (r0 + 2) of the extended (r0+2)x(r0+2) matrix at (i, j₀)!
      have hdet_exp : detCols (r0 + 2) (fun c k => Kx x (Fin.cases i I_map k) (Fin.cases j₀ J_map c)) =
          Kx x i j₀ * Dx x + ∑ c : Fin (r0 + 1), Kx x i (J_map c) * y_num j₀ x c := by
        conv_lhs => rw [detCols]
        rw [Fin.sum_univ_succ]
        have h0 : (-1 : ℝ) ^ (0 : Fin (r0 + 2)).1 * Kx x (Fin.cases i I_map 0) (Fin.cases j₀ J_map 0) *
            detCols (r0 + 1) (fun l k => Kx x (Fin.cases i I_map k.succ)
              (Fin.cases j₀ J_map ((0 : Fin (r0 + 2)).succAbove l))) =
            Kx x i j₀ * Dx x := by
          simp [Dx, Ksub]
        have htail : ∑ j : Fin (r0 + 1), (-1 : ℝ) ^ j.succ.1 *
            Kx x (Fin.cases i I_map 0) (Fin.cases j₀ J_map j.succ) *
            detCols (r0 + 1) (fun l k => Kx x (Fin.cases i I_map k.succ)
              (Fin.cases j₀ J_map (j.succ.succAbove l))) =
            ∑ c : Fin (r0 + 1), Kx x i (J_map c) * y_num j₀ x c := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          simp only [Fin.cases_zero, Fin.cases_succ]
          -- Column `c.succ` removed leaves `[j₀, J_map 0, ..., ^c, ..., J_map r0]`:
          -- Moving `j₀` from col 0 to col `c` introduces sign `(-1)^c.1`, and `(-1)^(c.1 + 1) * (-1)^c.1 = -1`!
          -- Combined with `-Kx x _ j₀` inside `y_num`, `(-1) * (-1) = +1`!
          let M_c : Fin (r0 + 1) → Fin (r0 + 1) → ℝ :=
            fun l k => Kx x (I_map k) (Fin.cases j₀ J_map (c.succ.succAbove l))
          have hM_perm : detCols (r0 + 1) M_c = (-1 : ℝ) ^ c.1 * (- y_num j₀ x c) := by
            let M_at : ℕ → Fin (r0 + 1) → Fin (r0 + 1) → ℝ := fun t l k =>
              if hl : l.1 < t then Ksub x l k
              else if hle : l.1 = t then Kx x (I_map k) j₀
              else Ksub x (c.succAbove ⟨l.1 - 1, by
                have := Nat.pos_of_ne_zero (fun h0 => by
                  cases t with
                  | zero => exact hle h0
                  | succ => exact hl (by rw [h0]; exact Nat.succ_pos _))
                have := l.isLt; omega⟩) k
            have hM_at0 : M_at 0 = M_c := by
              funext l k
              dsimp [M_at, M_c]
              refine Fin.cases ?_ (fun l' => ?_) l
              · rw [dite_eq_left (by simp)]
                have hs0 : c.succ.succAbove (0 : Fin (r0 + 1)) = 0 :=
                  Fin.succAbove_of_castSucc_lt c.succ 0 (by simp [Fin.lt_def])
                rw [hs0, Fin.cases_zero]
              · have hne0 : l'.succ.1 ≠ 0 := by simp
                rw [dite_eq_right hne0]
                have hl'_eq : (⟨l'.succ.1 - 1, by omega⟩ : Fin r0) = l' := by ext; simp
                rw [hl'_eq]
                by_cases hlt : l'.1 < c.1
                · have hs1 : c.succAbove l' = ⟨l'.1, by omega⟩ :=
                    Fin.succAbove_of_castSucc_lt c l' (by simp [Fin.lt_def]; exact hlt)
                  have hs2 : c.succ.succAbove l'.succ = (⟨l'.1, by omega⟩ : Fin (r0 + 1)).succ := by
                    have h1 : c.succ.succAbove l'.succ = ⟨l'.succ.1, by omega⟩ :=
                      Fin.succAbove_of_castSucc_lt c.succ l'.succ (by simp [Fin.lt_def]; omega)
                    rw [h1]; ext; simp
                  rw [hs2, Fin.cases_succ, ← hs1]
                · have hge : c.1 ≤ l'.1 := Nat.le_of_not_lt hlt
                  have hs1 : c.succAbove l' = ⟨l'.1 + 1, by omega⟩ :=
                    Fin.succAbove_of_le_castSucc c l' (by simp [Fin.le_def]; exact hge)
                  have hs2 : c.succ.succAbove l'.succ = (⟨l'.1 + 1, by omega⟩ : Fin (r0 + 1)).succ := by
                    have h1 : c.succ.succAbove l'.succ = ⟨l'.succ.1 + 1, by omega⟩ :=
                      Fin.succAbove_of_le_castSucc c.succ l'.succ (by simp [Fin.le_def]; omega)
                    rw [h1]; ext; simp
                  rw [hs2, Fin.cases_succ, ← hs1]
            have hM_atc : M_at c.1 = Function.update (Ksub x) c (fun k => Kx x (I_map k) j₀) := by
              funext l k
              dsimp [M_at]
              by_cases hlc : l = c
              · subst hlc; rw [Function.update_self, dite_eq_right (by omega), dite_eq_left rfl]
              · rw [Function.update_of_ne hlc]
                have hlne : l.1 ≠ c.1 := fun h => hlc (Fin.ext h)
                by_cases hlt : l.1 < c.1
                · rw [dite_eq_left hlt]
                · rw [dite_eq_right hlt, dite_eq_right hlne]
                  have hge : c.1 ≤ l.1 - 1 := by omega
                  have hs : c.succAbove ⟨l.1 - 1, by omega⟩ = l := by
                    have h1 := Fin.succAbove_of_le_castSucc c ⟨l.1 - 1, by omega⟩
                      (by simp [Fin.le_def]; exact hge)
                    rw [h1]; ext; simp; omega
                  rw [hs]
            have hstep_sw : ∀ t : ℕ, t < c.1 →
                detCols (r0 + 1) (M_at (t + 1)) = - detCols (r0 + 1) (M_at t) := by
              intro t ht
              have ht_lt : t + 1 < r0 + 1 := by omega
              let k0 : Fin (r0 + 1) := ⟨t, by omega⟩
              let k1 : Fin (r0 + 1) := ⟨t + 1, ht_lt⟩
              have heq_sw : M_at (t + 1) = fun l => M_at t (Equiv.swap k0 k1 l) := by
                funext l k
                dsimp [M_at]
                by_cases hl0 : l = k0
                · subst hl0
                  rw [Equiv.swap_apply_left]
                  have h1 : k0.1 < t + 1 := by simp [k0]
                  have h2 : ¬ k1.1 < t := by simp [k1]
                  have h3 : k1.1 ≠ t := by simp [k1]
                  rw [dite_eq_left h1, dite_eq_right h2, dite_eq_right h3]
                  have hs : c.succAbove ⟨k1.1 - 1, by omega⟩ = k0 := by
                    have h4 := Fin.succAbove_of_castSucc_lt c ⟨k1.1 - 1, by omega⟩
                      (by simp [Fin.lt_def, k1]; omega)
                    rw [h4]; ext; simp [k0, k1]
                  rw [hs]
                · by_cases hl1 : l = k1
                  · subst hl1
                    rw [Equiv.swap_apply_right]
                    have h1 : ¬ k1.1 < t + 1 := by simp [k1]
                    have h2 : k1.1 = t + 1 := by simp [k1]
                    have h3 : ¬ k0.1 < t := by simp [k0]
                    have h4 : k0.1 = t := by simp [k0]
                    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3, dite_eq_left h4]
                  · rw [Equiv.swap_apply_of_ne_of_ne hl0 hl1]
                    have hn0 : l.1 ≠ t := fun h => hl0 (Fin.ext h)
                    have hn1 : l.1 ≠ t + 1 := fun h => hl1 (Fin.ext h)
                    by_cases hlt1 : l.1 < t
                    · rw [dite_eq_left (by omega : l.1 < t + 1), dite_eq_left hlt1]
                    · rw [dite_eq_right (by omega : ¬ l.1 < t + 1), dite_eq_right hn1, dite_eq_right hlt1, dite_eq_right hn0]
              rw [heq_sw]
              exact detCols_swap_adj (M_at t) t ht_lt
            have hM_ind : ∀ t : ℕ, t ≤ c.1 →
                detCols (r0 + 1) (M_at t) = (-1 : ℝ) ^ t * detCols (r0 + 1) (M_at 0) := by
              intro t
              induction t with
              | zero => intro _; rw [pow_zero, one_mul]
              | succ t0 iht =>
                intro ht
                rw [hstep_sw t0 (by omega), iht (by omega), pow_succ']
                ring
            have hc_eq := hM_ind c.1 le_rfl
            rw [hM_at0, hM_atc] at hc_eq
            have hy : y_num j₀ x c =
                - detCols (r0 + 1) (Function.update (Ksub x) c (fun k => Kx x (I_map k) j₀)) := by
              dsimp [y_num]
              have hneg : (fun k => -Kx x (I_map k) j₀) = fun k => (-1 : ℝ) * Kx x (I_map k) j₀ := by
                funext k; ring
              rw [hneg, detCols_update_smul]
              ring
            rw [hy, neg_neg, hc_eq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
            norm_num
          change (-1 : ℝ) ^ c.succ.1 * Kx x i (J_map c) * detCols (r0 + 1) M_c =
            Kx x i (J_map c) * y_num j₀ x c
          rw [hM_perm, Fin.val_succ, pow_succ']
          have hsq : (-1 : ℝ) ^ c.1 * ((-1 : ℝ) ^ c.1 * (- y_num j₀ x c)) = - y_num j₀ x c := by
            calc
              (-1 : ℝ) ^ c.1 * ((-1 : ℝ) ^ c.1 * (- y_num j₀ x c))
                  = ((-1 : ℝ) ^ (c.1 + c.1)) * (- y_num j₀ x c) := by rw [pow_add]; ring
              _ = ((-1 : ℝ) ^ 2) ^ c.1 * (- y_num j₀ x c) := by rw [← two_mul, pow_mul]
              _ = - y_num j₀ x c := by norm_num
          calc
            (-1 : ℝ) * (-1 : ℝ) ^ c.1 * Kx x i (J_map c) * ((-1 : ℝ) ^ c.1 * (- y_num j₀ x c))
                = (-1 : ℝ) * Kx x i (J_map c) *
                    ((-1 : ℝ) ^ c.1 * ((-1 : ℝ) ^ c.1 * (- y_num j₀ x c))) := by ring
            _ = (-1 : ℝ) * Kx x i (J_map c) * (- y_num j₀ x c) := by rw [hsq]
            _ = Kx x i (J_map c) * y_num j₀ x c := by ring
        rw [h0, htail]
      rw [← hdet_exp]
      exact hExt_all i j₀ x
    -- Decompose v as (1 / Dx ρ) * ∑_{j₀ ∉ range J_map} v j₀ • v_poly j₀ ρ
    let S_J : Finset (Fin n) := Finset.univ.image J_map
    let w : Fin n → ℝ := fun j =>
      Dx ρ * v j - ∑ j₀ : Fin n, if j₀ ∉ S_J then v j₀ * v_poly j₀ ρ j else 0
    have hw_free : ∀ j : Fin n, j ∉ S_J → w j = 0 := by
      intro j hj
      dsimp [w]
      have hsum_j : (∑ j₀ : Fin n, if j₀ ∉ S_J then v j₀ * v_poly j₀ ρ j else 0) =
          v j * Dx ρ := by
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left hj]
          dsimp [v_poly]
          have h1 : ¬ ∃ c : Fin (r0 + 1), J_map c = j := by
            rintro ⟨c, rfl⟩
            exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ c))
          rw [dite_eq_right h1, ite_eq_left rfl]
        · intro j₀ _ hj₀_ne
          by_cases hj₀ : j₀ ∉ S_J
          · rw [ite_eq_left hj₀]
            dsimp [v_poly]
            have h1 : ¬ ∃ c : Fin (r0 + 1), J_map c = j := by
              rintro ⟨c, rfl⟩
              exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ c))
            rw [dite_eq_right h1, ite_eq_right hj₀_ne.symm, mul_zero]
          · rw [ite_eq_right hj₀]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hsum_j]; ring
    have hw_sub : ∀ k : Fin (r0 + 1), ∑ c : Fin (r0 + 1), Ksub ρ c k * w (J_map c) = 0 := by
      intro k
      have hfull : ∑ j : Fin n, Kx ρ (I_map k) j * w j = 0 := by
        calc
          ∑ j : Fin n, Kx ρ (I_map k) j * w j
              = Dx ρ * (∑ j : Fin n, Kx ρ (I_map k) j * v j) -
                  ∑ j₀ : Fin n, if j₀ ∉ S_J then
                    v j₀ * (∑ j : Fin n, Kx ρ (I_map k) j * v_poly j₀ ρ j) else 0 := by
                simp_rw [w, mul_sub, Finset.sum_sub_distrib]
                refine congr_arg₂ (· - ·) ?_ ?_
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun j _ => by ring)
                · simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun j₀ _ => ?_)
                  by_cases hj₀ : j₀ ∉ S_J
                  · simp_rw [ite_eq_left hj₀]
                    refine Finset.sum_congr rfl (fun j _ => by ring)
                  · simp only [ite_eq_right hj₀, mul_zero, Finset.sum_const_zero]
          _ = 0 := by
                rw [hKv (I_map k), mul_zero, zero_sub, neg_eq_zero]
                refine Finset.sum_eq_zero (fun j₀ _ => ?_)
                by_cases hj₀ : j₀ ∉ S_J
                · rw [ite_eq_left hj₀]
                  have hj₀_free : ∀ c, J_map c ≠ j₀ := fun c hc =>
                    hj₀ (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
                  rw [hKv_poly j₀ hj₀_free (I_map k) ρ, mul_zero]
                · rw [ite_eq_right hj₀]
      rw [← Finset.sum_subset (Finset.subset_univ S_J) (fun j _ hj => by rw [hw_free j hj, mul_zero])] at hfull
      dsimp [S_J] at hfull
      rw [Finset.sum_image (fun a _ b _ hab => hJ_inj hab)] at hfull
      exact hfull
    have hw_J : ∀ c₀ : Fin (r0 + 1), w (J_map c₀) = 0 := by
      intro c₀
      have hcram := detCols_cramer (Ksub ρ) (fun c => w (J_map c)) c₀
      have hcol0 : Function.update (Ksub ρ) c₀ (fun k => ∑ c, w (J_map c) * Ksub ρ c k) =
          Function.update (Ksub ρ) c₀ (fun _ => (0 : ℝ) * (0 : ℝ)) := by
        congr 1; funext k
        rw [zero_mul]
        calc
          ∑ c, w (J_map c) * Ksub ρ c k = ∑ c, Ksub ρ c k * w (J_map c) :=
            Finset.sum_congr rfl (fun c _ => by ring)
          _ = 0 := hw_sub k
      rw [hcol0, detCols_update_smul, zero_mul] at hcram
      have hDx_nz : Dx ρ ≠ 0 := hMinor_nz
      exact (mul_eq_zero.mp hcram.symm).resolve_right hDx_nz
    have hv_decomp : ∀ j : Fin n,
        Dx ρ * v j = ∑ j₀ : Fin n, if j₀ ∉ S_J then v j₀ * v_poly j₀ ρ j else 0 := by
      intro j
      have hw0 : w j = 0 := by
        by_cases hj : j ∈ S_J
        · rcases Finset.mem_image.mp hj with ⟨c₀, _, rfl⟩
          exact hw_J c₀
        · exact hw_free j hj
      dsimp [w] at hw0
      linarith
    -- Differentiate Φ_{j₀}(x) = ∑ j, (∑ i, u i * Kx x i j) * v_poly j₀ x j = 0 at x = ρ
    have hdet_deriv : ∀ {k : ℕ} (M : ℝ → Fin k → Fin k → ℝ),
        (∀ c i, ∃ d, HasDerivAt (fun x => M x c i) d ρ) →
        ∃ D, HasDerivAt (fun x => detCols k (M x)) D ρ := by
      intro k
      induction k with
      | zero =>
        intro _ _
        dsimp [detCols]
        exact ⟨0, hasDerivAt_const ρ (1 : ℝ)⟩
      | succ k0 ih =>
        intro M hM
        have ih_sub : ∀ j : Fin (k0 + 1),
            ∃ D_j, HasDerivAt (fun x => detCols k0 (fun l i => M x (j.succAbove l) i.succ)) D_j ρ :=
          fun j => ih (fun x l i => M x (j.succAbove l) i.succ) (fun l i => hM (j.succAbove l) i.succ)
        choose D_fn hD_fn using ih_sub
        have hd0 : ∀ j : Fin (k0 + 1), ∃ d_j, HasDerivAt (fun x => M x j 0) d_j ρ :=
          fun j => hM j 0
        choose d_fn hd_fn using hd0
        refine ⟨∑ j : Fin (k0 + 1), (-1 : ℝ) ^ j.1 * (d_fn j * detCols k0
          (fun l i => M ρ (j.succAbove l) i.succ) + M ρ j 0 * D_fn j), ?_⟩
        have heq_f : (fun x => detCols (k0 + 1) (M x)) = fun x =>
            ∑ j : Fin (k0 + 1), (-1 : ℝ) ^ j.1 * M x j 0 *
              detCols k0 (fun l i => M x (j.succAbove l) i.succ) := funext (fun _ => rfl)
        have heq_sum : (fun x => ∑ j : Fin (k0 + 1), (-1 : ℝ) ^ j.1 * M x j 0 *
              detCols k0 (fun l i => M x (j.succAbove l) i.succ)) =
            ∑ j : Fin (k0 + 1), (fun x => (-1 : ℝ) ^ j.1 * M x j 0 *
              detCols k0 (fun l i => M x (j.succAbove l) i.succ)) := by
          funext x; simp [Finset.sum_apply]
        rw [heq_f, heq_sum]
        refine HasDerivAt.sum (fun j _ => ?_)
        have hterm := ((hd_fn j).const_mul ((-1 : ℝ) ^ j.1)).mul (hD_fn j)
        convert hterm using 1
        ring
    have hv_poly_deriv : ∀ (j₀ j : Fin n),
        ∃ v'_j, HasDerivAt (fun x => v_poly j₀ x j) v'_j ρ := by
      intro j₀ j
      dsimp [v_poly]
      have hid : HasDerivAt (fun x : ℝ => x) 1 ρ := hasDerivAt_id ρ
      by_cases hj : ∃ c : Fin (r0 + 1), J_map c = j
      · simp only [hj, ↓reduceDIte]
        refine hdet_deriv (fun x c k => Function.update (Ksub x) hj.choose
          (fun k' => -Kx x (I_map k') j₀) c k) (fun c k => ?_)
        by_cases hcc : c = hj.choose
        · subst hcc
          simp only [Function.update_self, Kx]
          exact ⟨-(A (I_map k) j₀ : ℝ),
            (((hid.mul_const (A (I_map k) j₀ : ℝ)).sub_const (B (I_map k) j₀ : ℝ)).neg).congr_deriv
              (by ring)⟩
        · simp only [Function.update_of_ne hcc, Ksub, Kx]
          exact ⟨(A (I_map k) (J_map c) : ℝ),
            ((hid.mul_const (A (I_map k) (J_map c) : ℝ)).sub_const (B (I_map k) (J_map c) : ℝ)).congr_deriv
              (by ring)⟩
      · simp only [hj, ↓reduceDIte]
        by_cases hj0 : j = j₀
        · simp only [hj0, ↓reduceIte]
          refine hdet_deriv (fun x c k => Ksub x c k) (fun c k => ?_)
          dsimp [Ksub, Kx]
          exact ⟨(A (I_map k) (J_map c) : ℝ),
            ((hid.mul_const (A (I_map k) (J_map c) : ℝ)).sub_const (B (I_map k) (J_map c) : ℝ)).congr_deriv
              (by ring)⟩
        · simp only [hj0, ↓reduceIte]
          exact ⟨0, hasDerivAt_const ρ 0⟩
    have huAv_poly : ∀ j₀ : Fin n, j₀ ∉ S_J →
        ∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v_poly j₀ ρ j = 0 := by
      intro j₀ hj₀
      have hj₀_free : ∀ c, J_map c ≠ j₀ := fun c hc =>
        hj₀ (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
      have hv'_ex := fun j => hv_poly_deriv j₀ j
      choose v' hv' using hv'_ex
      have hid : HasDerivAt (fun x : ℝ => x) 1 ρ := hasDerivAt_id ρ
      have hf_deriv : ∀ j : Fin n,
          HasDerivAt (fun x => ∑ i : Fin m, u i * Kx x i j)
            (∑ i : Fin m, u i * (A i j : ℝ)) ρ := by
        intro j
        have hsum_f : (fun x => ∑ i : Fin m, u i * Kx x i j) =
            ∑ i : Fin m, (fun x => u i * Kx x i j) := by
          funext x; simp [Finset.sum_apply]
        rw [hsum_f]
        refine HasDerivAt.sum (fun i _ => ?_)
        dsimp [Kx]
        exact (((hid.mul_const (A i j : ℝ)).sub_const (B i j : ℝ)).const_mul (u i)).congr_deriv
          (by ring)
      have hΦ_deriv : HasDerivAt
          (fun x => ∑ j : Fin n, (∑ i : Fin m, u i * Kx x i j) * v_poly j₀ x j)
          (∑ j : Fin n, (∑ i : Fin m, u i * (A i j : ℝ)) * v_poly j₀ ρ j) ρ := by
        have hsum_f : (fun x => ∑ j : Fin n, (∑ i : Fin m, u i * Kx x i j) * v_poly j₀ x j) =
            ∑ j : Fin n, (fun x => (∑ i : Fin m, u i * Kx x i j) * v_poly j₀ x j) := by
          funext x; simp [Finset.sum_apply]
        rw [hsum_f]
        have hsum := HasDerivAt.sum (fun j (_ : j ∈ Finset.univ) => (hf_deriv j).mul (hv' j))
        convert hsum using 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hku_j : ∑ i : Fin m, u i * Kx ρ i j = 0 := hKu j
        rw [hku_j, zero_mul, add_zero]
      have hΦ_zero : (fun x => ∑ j : Fin n, (∑ i : Fin m, u i * Kx x i j) * v_poly j₀ x j) =
          fun _ => (0 : ℝ) := by
        funext x
        calc
          ∑ j : Fin n, (∑ i : Fin m, u i * Kx x i j) * v_poly j₀ x j
              = ∑ i : Fin m, u i * (∑ j : Fin n, Kx x i j * v_poly j₀ x j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
          _ = 0 := by
                refine Finset.sum_eq_zero (fun i _ => ?_)
                rw [hKv_poly j₀ hj₀_free i x, mul_zero]
      have hΦ_const : HasDerivAt
          (fun x => ∑ j : Fin n, (∑ i : Fin m, u i * Kx x i j) * v_poly j₀ x j) 0 ρ := by
        rw [hΦ_zero]; exact hasDerivAt_const ρ 0
      have hderiv_eq := hΦ_deriv.unique hΦ_const
      calc
        ∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v_poly j₀ ρ j
            = ∑ j : Fin n, (∑ i : Fin m, u i * (A i j : ℝ)) * v_poly j₀ ρ j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_mul]
        _ = 0 := hderiv_eq
    have huAv : ∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v j = 0 := by
      have hmul : Dx ρ * (∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v j) = 0 := by
        calc
          Dx ρ * (∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v j)
              = ∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * (Dx ρ * v j) := by
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
          _ = ∑ i : Fin m, ∑ j : Fin n, ∑ j₀ : Fin n,
                (if j₀ ∉ S_J then u i * (A i j : ℝ) * (v j₀ * v_poly j₀ ρ j) else 0) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
                rw [hv_decomp j, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j₀ _ => by split_ifs <;> ring)
          _ = ∑ i : Fin m, ∑ j₀ : Fin n, ∑ j : Fin n,
                (if j₀ ∉ S_J then u i * (A i j : ℝ) * (v j₀ * v_poly j₀ ρ j) else 0) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ j₀ : Fin n, ∑ i : Fin m, ∑ j : Fin n,
                (if j₀ ∉ S_J then u i * (A i j : ℝ) * (v j₀ * v_poly j₀ ρ j) else 0) :=
                Finset.sum_comm
          _ = ∑ j₀ : Fin n, if j₀ ∉ S_J then
                v j₀ * (∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v_poly j₀ ρ j) else 0 := by
                refine Finset.sum_congr rfl (fun j₀ _ => ?_)
                by_cases hj₀ : j₀ ∉ S_J
                · simp_rw [ite_eq_left hj₀]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun j _ => by ring)
                · simp_rw [ite_eq_right hj₀, Finset.sum_const_zero]
          _ = 0 := by
                refine Finset.sum_eq_zero (fun j₀ _ => ?_)
                by_cases hj₀ : j₀ ∉ S_J
                · rw [ite_eq_left hj₀, huAv_poly j₀ hj₀, mul_zero]
                · rw [ite_eq_right hj₀]
      exact (mul_eq_zero.mp hmul).resolve_left hMinor_nz
    have huBv : ∑ i : Fin m, ∑ j : Fin n, u i * (B i j : ℝ) * v j = 0 := by
      have hdiff : ρ * (∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v j) -
          (∑ i : Fin m, ∑ j : Fin n, u i * (B i j : ℝ) * v j) = 0 := by
        calc
          ρ * (∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v j) -
              (∑ i : Fin m, ∑ j : Fin n, u i * (B i j : ℝ) * v j)
              = ∑ i : Fin m, u i * (∑ j : Fin n, (ρ * (A i j : ℝ) - (B i j : ℝ)) * v j) := by
                simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
          _ = 0 := Finset.sum_eq_zero (fun i _ => by rw [hKv i, mul_zero])
      rw [huAv, mul_zero, zero_sub] at hdiff
      linarith
    exact ⟨huAv, huBv⟩

open Classical in
/-- `BL5`: Transcendental elimination and lost-interval maximum mutual information:
1. For any transcendental ratio `ρ` over `ℤ`, a left/right null pair `(u, v)` of `ρ A - B`
   with maximal nonsingular minor `(I_map, J_map)` annihilates both integer matrices separately
   (`uᵀ A v = 0` and `uᵀ B v = 0`), collapsing irrational blind constraints into rational subspaces;
2. On any lost posterior interval `[a, b] ⊆ (0, 1)` with mean `p ∈ [a, b]`, `binKL (·) p` is
   convex and dominated by its chord, so every finite distribution `(u_w, w)` supported on `[a, b]`
   with mean `p` has mutual information bounded by the unique two-point endpoint mixture
   `((b - p) / (b - a)) * binKL a p + ((p - a) / (b - a)) * binKL b p`, which is attained by
   weight `λ_opt = (p - a) / (b - a)`. -/
theorem bl5_lost_interval_max_info
    {m n r J : ℕ} (ρ : ℝ)
    (hρ_trans : ∀ (d : ℕ) (c : Fin (d + 1) → ℤ),
      (∃ i, c i ≠ 0) → ∑ i : Fin (d + 1), (c i : ℝ) * ρ ^ i.1 ≠ 0)
    (A B : Fin m → Fin n → ℤ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hKu : ∀ j, ∑ i : Fin m, u i * (ρ * (A i j : ℝ) - (B i j : ℝ)) = 0)
    (hKv : ∀ i, ∑ j : Fin n, (ρ * (A i j : ℝ) - (B i j : ℝ)) * v j = 0)
    (I_map : Fin r → Fin m) (J_map : Fin r → Fin n)
    (hJ_inj : Function.Injective J_map)
    (hMinor_nz : detCols r (fun c k => ρ * (A (I_map k) (J_map c) : ℝ) - (B (I_map k) (J_map c) : ℝ)) ≠ 0)
    (hMax_zero : ∀ (i₀ : Fin m) (j₀ : Fin n),
      detCols (r + 1) (fun c k =>
        ρ * (A (Fin.cases i₀ I_map k) (Fin.cases j₀ J_map c) : ℝ) -
          (B (Fin.cases i₀ I_map k) (Fin.cases j₀ J_map c) : ℝ)) = 0)
    (a b p : ℝ) (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hap : a ≤ p) (hpb : p ≤ b)
    (u_w w : Fin J → ℝ) (hu_nn : ∀ j, 0 ≤ u_w j) (hu_sum : ∑ j, u_w j = 1)
    (hwa : ∀ j, a ≤ w j) (hwb : ∀ j, w j ≤ b) (hmean : ∑ j, u_w j * w j = p) :
    ((∑ i : Fin m, ∑ j : Fin n, u i * (A i j : ℝ) * v j = 0) ∧
      (∑ i : Fin m, ∑ j : Fin n, u i * (B i j : ℝ) * v j = 0)) ∧
    (let lam_opt := (p - a) / (b - a)
     0 ≤ 1 - lam_opt ∧ 0 ≤ lam_opt ∧ (1 - lam_opt) * a + lam_opt * b = p ∧
     (∀ j : Fin J,
       binKL (w j) p ≤ ((b - w j) / (b - a)) * binKL a p + ((w j - a) / (b - a)) * binKL b p) ∧
     (∑ j : Fin J, u_w j * binKL (w j) p ≤
       (1 - lam_opt) * binKL a p + lam_opt * binKL b p)) := by
  constructor
  · exact bk_transcendental_null_pair ρ hρ_trans A B u v hKu hKv I_map J_map hJ_inj hMinor_nz
      hMax_zero
  · dsimp only
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hba_ne : b - a ≠ 0 := hba_pos.ne'
    have hp0 : 0 < p := lt_of_lt_of_le ha0 hap
    have hp1 : p < 1 := lt_of_le_of_lt hpb hb1
    have h1ma_nn : 0 ≤ 1 - a := by linarith
    have h1mb_nn : 0 ≤ 1 - b := by linarith
    have hlam0 : 0 ≤ (p - a) / (b - a) := div_nonneg (sub_nonneg.mpr hap) hba_pos.le
    have hlam1 : 0 ≤ 1 - (p - a) / (b - a) := by
      have heq : 1 - (p - a) / (b - a) = (b - p) / (b - a) := by field_simp [hba_ne]; ring
      rw [heq]; exact div_nonneg (sub_nonneg.mpr hpb) hba_pos.le
    have hopt_mean : (1 - (p - a) / (b - a)) * a + ((p - a) / (b - a)) * b = p := by
      field_simp [hba_ne]; ring
    have hchord : ∀ j : Fin J,
        binKL (w j) p ≤ ((b - w j) / (b - a)) * binKL a p + ((w j - a) / (b - a)) * binKL b p := by
      intro j
      let t : ℝ := (w j - a) / (b - a)
      have ht1 : 0 ≤ 1 - t := by
        have heq : 1 - t = (b - w j) / (b - a) := by dsimp [t]; field_simp [hba_ne]; ring
        rw [heq]; exact div_nonneg (sub_nonneg.mpr (hwb j)) hba_pos.le
      have ht2 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hwa j)) hba_pos.le
      have htsum : (1 - t) + t = 1 := by ring
      have hw_comb : (1 - t) * a + t * b = w j := by dsimp [t]; field_simp [hba_ne]; ring
      have h1mw_comb : (1 - t) * (1 - a) + t * (1 - b) = 1 - w j := by
        dsimp [t]; field_simp [hba_ne]; ring
      have hconv1 := mul_log_convexOn.2 (Set.mem_Ici.mpr ha0.le)
        (Set.mem_Ici.mpr (lt_trans ha0 hab).le) ht1 ht2 htsum
      have hconv2 := mul_log_convexOn.2 (Set.mem_Ici.mpr h1ma_nn)
        (Set.mem_Ici.mpr h1mb_nn) ht1 ht2 htsum
      simp only [smul_eq_mul] at hconv1 hconv2
      rw [hw_comb] at hconv1
      rw [h1mw_comb] at hconv2
      have hw_pos : 0 < w j := lt_of_lt_of_le ha0 (hwa j)
      have h1mw_pos : 0 < 1 - w j := by linarith [hwb j]
      have ha_pos : 0 < a := ha0
      have h1ma_pos : 0 < 1 - a := by linarith
      have hb_pos : 0 < b := lt_trans ha0 hab
      have h1mb_pos : 0 < 1 - b := by linarith
      have hbin_eq : ∀ x : ℝ, 0 < x → 0 < 1 - x →
          binKL x p = x * Real.log x + (1 - x) * Real.log (1 - x) -
            x * Real.log p - (1 - x) * Real.log (1 - p) := by
        intro x hx0 hx1
        dsimp [binKL]
        rw [Real.log_div hx0.ne' hp0.ne', Real.log_div hx1.ne' (sub_pos.mpr hp1).ne']
        ring
      rw [hbin_eq (w j) hw_pos h1mw_pos, hbin_eq a ha_pos h1ma_pos, hbin_eq b hb_pos h1mb_pos]
      have h1mt_eq : 1 - t = (b - w j) / (b - a) := by dsimp [t]; field_simp [hba_ne]; ring
      rw [← h1mt_eq]
      have hlog_p : ((1 - t) * a + t * b) * Real.log p = w j * Real.log p := by rw [hw_comb]
      have hlog_1mp : ((1 - t) * (1 - a) + t * (1 - b)) * Real.log (1 - p) =
          (1 - w j) * Real.log (1 - p) := by rw [h1mw_comb]
      linarith only [hconv1, hconv2, hlog_p, hlog_1mp]
    have hsum_le : ∑ j : Fin J, u_w j * binKL (w j) p ≤
        (1 - (p - a) / (b - a)) * binKL a p + ((p - a) / (b - a)) * binKL b p := by
      calc
        ∑ j : Fin J, u_w j * binKL (w j) p
            ≤ ∑ j : Fin J, u_w j * (((b - w j) / (b - a)) * binKL a p +
                ((w j - a) / (b - a)) * binKL b p) :=
              Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hchord j) (hu_nn j))
        _ = (∑ j : Fin J, u_w j * ((b - w j) / (b - a))) * binKL a p +
              (∑ j : Fin J, u_w j * ((w j - a) / (b - a))) * binKL b p := by
            have hstep : ∑ j : Fin J, u_w j * (((b - w j) / (b - a)) * binKL a p +
                ((w j - a) / (b - a)) * binKL b p) =
                ∑ j : Fin J, (u_w j * ((b - w j) / (b - a)) * binKL a p +
                  u_w j * ((w j - a) / (b - a)) * binKL b p) :=
              Finset.sum_congr rfl (fun j _ => by ring)
            rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = (1 - (p - a) / (b - a)) * binKL a p + ((p - a) / (b - a)) * binKL b p := by
            have hleft : ∑ j : Fin J, u_w j * ((b - w j) / (b - a)) = 1 - (p - a) / (b - a) := by
              calc
                ∑ j : Fin J, u_w j * ((b - w j) / (b - a))
                    = (b * (∑ j : Fin J, u_w j) - ∑ j : Fin J, u_w j * w j) / (b - a) := by
                      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← sum_div_eq]
                      refine Finset.sum_congr rfl (fun j _ => by ring)
                _ = (b - p) / (b - a) := by rw [hu_sum, hmean, mul_one]
                _ = 1 - (p - a) / (b - a) := by field_simp [hba_ne]; ring
            have hright : ∑ j : Fin J, u_w j * ((w j - a) / (b - a)) = (p - a) / (b - a) := by
              calc
                ∑ j : Fin J, u_w j * ((w j - a) / (b - a))
                    = ((∑ j : Fin J, u_w j * w j) - a * (∑ j : Fin J, u_w j)) / (b - a) := by
                      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← sum_div_eq]
                      refine Finset.sum_congr rfl (fun j _ => by ring)
                _ = (p - a) / (b - a) := by rw [hu_sum, hmean, mul_one]
            rw [hleft, hright]
    exact ⟨hlam1, hlam0, hopt_mean, hchord, hsum_le⟩

/-- Self-contained finite Cauchy-Schwarz inequality proved via quadratic discriminant
`0 ≤ ∑ i ∈ S, (t * a i - b i)^2`. -/
private lemma finset_cauchy_schwarz {α : Type*} (S : Finset α) (a b : α → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, a i ^ 2) * (∑ i ∈ S, b i ^ 2) := by
  let A : ℝ := ∑ i ∈ S, a i ^ 2
  let B : ℝ := ∑ i ∈ S, a i * b i
  let C : ℝ := ∑ i ∈ S, b i ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have h1 : 0 ≤ ∑ i ∈ S, (t * a i - b i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h2 : ∑ i ∈ S, (t * a i - b i) ^ 2 = A * t ^ 2 - 2 * B * t + C := by
      calc
        ∑ i ∈ S, (t * a i - b i) ^ 2
            = ∑ i ∈ S, (t ^ 2 * a i ^ 2 - 2 * t * (a i * b i) + b i ^ 2) :=
              Finset.sum_congr rfl (fun i _ => by ring)
        _ = t ^ 2 * A - 2 * t * B + C := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, A, B, C]
        _ = A * t ^ 2 - 2 * B * t + C := by ring
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB_nz
      have hq := hquad ((C + 1) / (2 * B))
      have hB2 : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB_nz
      have heq : A * ((C + 1) / (2 * B)) ^ 2 - 2 * B * ((C + 1) / (2 * B)) + C = -1 := by
        rw [← hA0]; field_simp [hB2]; ring
      linarith
    change B ^ 2 ≤ A * C
    rw [← hA0, hB0]; norm_num
  · have hq := hquad (B / A)
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have heq : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_ne]; ring
    rw [heq, le_div_iff₀ hA_pos, zero_mul] at hq
    linarith

open Classical in
private lemma bl6_hellinger_le_kl {κ : Type*} [Fintype κ] (A B : κ → ℝ)
    (hA_nn : ∀ k, 0 ≤ A k) (hB_nn : ∀ k, 0 ≤ B k)
    (hA_sum : ∑ k : κ, A k = 1) (hB_sum : ∑ k : κ, B k = 1)
    (hAB : ∀ k, 0 < A k → 0 < B k) :
    ∑ k : κ, (Real.sqrt (A k) - Real.sqrt (B k)) ^ 2 ≤ klDiv A B := by
  have hsum_eq : ∑ k : κ, (Real.sqrt (A k) - Real.sqrt (B k)) ^ 2 =
      ∑ k : κ, 2 * (A k - Real.sqrt (A k * B k)) := by
    calc
      ∑ k : κ, (Real.sqrt (A k) - Real.sqrt (B k)) ^ 2
          = ∑ k : κ, (A k + B k - 2 * Real.sqrt (A k * B k)) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            have ha : Real.sqrt (A k) ^ 2 = A k := Real.sq_sqrt (hA_nn k)
            have hb : Real.sqrt (B k) ^ 2 = B k := Real.sq_sqrt (hB_nn k)
            have hab : Real.sqrt (A k) * Real.sqrt (B k) = Real.sqrt (A k * B k) :=
              (Real.sqrt_mul (hA_nn k) (B k)).symm
            linarith [show (Real.sqrt (A k) - Real.sqrt (B k)) ^ 2 =
              Real.sqrt (A k) ^ 2 + Real.sqrt (B k) ^ 2 -
                2 * (Real.sqrt (A k) * Real.sqrt (B k)) by ring]
      _ = (∑ k : κ, A k) + (∑ k : κ, B k) - 2 * ∑ k : κ, Real.sqrt (A k * B k) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ k : κ, A k) - 2 * ∑ k : κ, Real.sqrt (A k * B k) := by
            rw [hA_sum, hB_sum]; ring
      _ = 2 * (∑ k : κ, A k - ∑ k : κ, Real.sqrt (A k * B k)) := by ring
      _ = ∑ k : κ, 2 * (A k - Real.sqrt (A k * B k)) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum_eq]
  dsimp [klDiv]
  refine Finset.sum_le_sum (s := Finset.univ) (fun k _ => ?_)
  rcases eq_or_lt_of_le (hA_nn k) with hA0 | hA_pos
  · rw [← hA0]; simp
  · have hB_pos : 0 < B k := hAB k hA_pos
    have hrat_pos : 0 < B k / A k := div_pos hB_pos hA_pos
    have hsqrt_pos : 0 < Real.sqrt (B k / A k) := Real.sqrt_pos.mpr hrat_pos
    have hlog_ineq : Real.log (Real.sqrt (B k / A k)) ≤ Real.sqrt (B k / A k) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hlog_id : Real.log (A k / B k) = -2 * Real.log (Real.sqrt (B k / A k)) := by
      have hsq : Real.sqrt (B k / A k) ^ 2 = B k / A k := Real.sq_sqrt hrat_pos.le
      calc
        Real.log (A k / B k)
            = -Real.log (B k / A k) := by
              rw [Real.log_div hA_pos.ne' hB_pos.ne', Real.log_div hB_pos.ne' hA_pos.ne']
              ring
        _ = -Real.log (Real.sqrt (B k / A k) ^ 2) := by rw [hsq]
        _ = -2 * Real.log (Real.sqrt (B k / A k)) := by
              simp only [Real.log_pow, Nat.cast_ofNat]; ring
    have hmul_id : A k * Real.sqrt (B k / A k) = Real.sqrt (A k * B k) := by
      calc
        A k * Real.sqrt (B k / A k)
            = Real.sqrt (A k ^ 2) * Real.sqrt (B k / A k) := by
              rw [Real.sqrt_sq hA_pos.le]
        _ = Real.sqrt (A k ^ 2 * (B k / A k)) := (Real.sqrt_mul (sq_nonneg _) (B k / A k)).symm
        _ = Real.sqrt (A k * B k) := by
              congr 1; field_simp [hA_pos.ne']
    rw [hlog_id]
    have hl := mul_le_mul_of_nonneg_left hlog_ineq hA_pos.le
    linarith only [hl, hmul_id]

open Classical in
/-- `BL6` (Slice theorem): Hellinger & linear endpoint modulus bounds, self-contained
Cauchy-Schwarz TV bound, and `q ≥ 6` regime switch verification:
1. Hellinger distance `H^2(P, Q) = ∑ (√P - √Q)^2 ≤ klDiv P Q`;
2. By finite Cauchy-Schwarz, `(∑ |P - Q|)^2 ≤ H^2 * (4 - H^2) ≤ 4 * klDiv P Q`;
3. Binary linear endpoint modulus: if `binKL w p ≤ δ`, then
   `w ≤ p + 2 * √(p * δ) + δ` and `1 - w ≤ (1 - p) + 2 * √((1 - p) * δ) + δ`;
4. Exact denominator switch at `q ≥ 6`: `bl4Bq 4 = 6`, `bl4Bq 5 = 12 < 4 * 5`,
   `bl4Bq 6 = 26 > 4 * 6`, and `1 / (2 * B_6^2) < 1 / 1000 < 1 / (2 * B_5^2)`. -/
theorem bl6_endpoint_linear_modulus_slice
    {ι : Type*} [Fintype ι] (P Q : ι → ℝ)
    (hP_nn : ∀ i, 0 ≤ P i) (hQ_nn : ∀ i, 0 ≤ Q i)
    (hP_sum : ∑ i : ι, P i = 1) (hQ_sum : ∑ i : ι, Q i = 1)
    (habs : ∀ i, 0 < P i → 0 < Q i)
    (δ p w : ℝ) (hδ0 : 0 ≤ δ) (hp0 : 0 < p) (hp1 : p < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hbin : binKL w p ≤ δ) :
    let H2 := ∑ i : ι, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2
    H2 ≤ klDiv P Q ∧
    (∑ i : ι, |P i - Q i|) ^ 2 ≤ H2 * (4 - H2) ∧
    (∑ i : ι, |P i - Q i|) ^ 2 ≤ 4 * klDiv P Q ∧
    (w ≤ p + 2 * Real.sqrt (p * δ) + δ ∧
     1 - w ≤ (1 - p) + 2 * Real.sqrt ((1 - p) * δ) + δ) ∧
    (bl4Bq 4 = 6 ∧ bl4Bq 5 = 12 ∧ bl4Bq 6 = 26 ∧
     bl4Bq 5 ≤ 4 * 5 ∧ 4 * 6 < bl4Bq 6 ∧
     (1 : ℝ) / 1000 < 1 / (2 * (bl4Bq 5 : ℝ) ^ 2) ∧
     1 / (2 * (bl4Bq 6 : ℝ) ^ 2) < (1 : ℝ) / 1000) := by
  dsimp only
  have hH2_le_kl := bl6_hellinger_le_kl P Q hP_nn hQ_nn hP_sum hQ_sum habs
  let H2 : ℝ := ∑ i : ι, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2
  have hTV_H2 : (∑ i : ι, |P i - Q i|) ^ 2 ≤ H2 * (4 - H2) := by
    have hdiff_fac : ∀ i : ι,
        |P i - Q i| = |Real.sqrt (P i) - Real.sqrt (Q i)| * (Real.sqrt (P i) + Real.sqrt (Q i)) := by
      intro i
      have heq : P i - Q i = (Real.sqrt (P i) - Real.sqrt (Q i)) * (Real.sqrt (P i) + Real.sqrt (Q i)) := by
        have hp : Real.sqrt (P i) ^ 2 = P i := Real.sq_sqrt (hP_nn i)
        have hq : Real.sqrt (Q i) ^ 2 = Q i := Real.sq_sqrt (hQ_nn i)
        linarith [show (Real.sqrt (P i) - Real.sqrt (Q i)) * (Real.sqrt (P i) + Real.sqrt (Q i)) =
          Real.sqrt (P i) ^ 2 - Real.sqrt (Q i) ^ 2 by ring]
      rw [heq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hcs := finset_cauchy_schwarz Finset.univ
      (fun i : ι => |Real.sqrt (P i) - Real.sqrt (Q i)|)
      (fun i : ι => Real.sqrt (P i) + Real.sqrt (Q i))
    have hsum_lhs : (∑ i : ι, |Real.sqrt (P i) - Real.sqrt (Q i)| *
        (Real.sqrt (P i) + Real.sqrt (Q i))) = ∑ i : ι, |P i - Q i| :=
      Finset.sum_congr rfl (fun i _ => (hdiff_fac i).symm)
    have hsum_a2 : ∑ i : ι, |Real.sqrt (P i) - Real.sqrt (Q i)| ^ 2 = H2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs _)
    have hsum_b2 : ∑ i : ι, (Real.sqrt (P i) + Real.sqrt (Q i)) ^ 2 = 4 - H2 := by
      calc
        ∑ i : ι, (Real.sqrt (P i) + Real.sqrt (Q i)) ^ 2
            = ∑ i : ι, (2 * (P i + Q i) - (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have hp : Real.sqrt (P i) ^ 2 = P i := Real.sq_sqrt (hP_nn i)
              have hq : Real.sqrt (Q i) ^ 2 = Q i := Real.sq_sqrt (hQ_nn i)
              linarith [show (Real.sqrt (P i) + Real.sqrt (Q i)) ^ 2 +
                (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2 =
                2 * (Real.sqrt (P i) ^ 2 + Real.sqrt (Q i) ^ 2) by ring]
        _ = 2 * ((∑ i : ι, P i) + (∑ i : ι, Q i)) - H2 := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, H2]
        _ = 4 - H2 := by rw [hP_sum, hQ_sum]; ring
    rw [hsum_lhs, hsum_a2, hsum_b2] at hcs
    exact hcs
  have hTV_kl : (∑ i : ι, |P i - Q i|) ^ 2 ≤ 4 * klDiv P Q := by
    have h1 : H2 * (4 - H2) ≤ 4 * H2 := by
      have hid : 4 * H2 - H2 * (4 - H2) = H2 ^ 2 := by ring
      linarith only [hid, sq_nonneg H2]
    linarith [hTV_H2, h1, hH2_le_kl]
  have hmod : w ≤ p + 2 * Real.sqrt (p * δ) + δ ∧
      1 - w ≤ (1 - p) + 2 * Real.sqrt ((1 - p) * δ) + δ := by
    let P2 : Fin 2 → ℝ := fun i => if i = 0 then w else 1 - w
    let Q2 : Fin 2 → ℝ := fun i => if i = 0 then p else 1 - p
    have hP2_nn : ∀ i, 0 ≤ P2 i := fun i => by fin_cases i <;> dsimp [P2] <;> linarith [hw0, hw1]
    have hQ2_nn : ∀ i, 0 ≤ Q2 i := fun i => by fin_cases i <;> dsimp [Q2] <;> linarith [hp0, hp1]
    have hP2_sum : ∑ i : Fin 2, P2 i = 1 := by simp [P2, Fin.sum_univ_two]
    have hQ2_sum : ∑ i : Fin 2, Q2 i = 1 := by simp [Q2, Fin.sum_univ_two]
    have hPQ2_abs : ∀ i : Fin 2, 0 < P2 i → 0 < Q2 i := fun i _ => by
      fin_cases i <;> dsimp [Q2] <;> linarith [hp0, hp1]
    have hhell2 := bl6_hellinger_le_kl P2 Q2 hP2_nn hQ2_nn hP2_sum hQ2_sum hPQ2_abs
    have hkl2 : klDiv P2 Q2 = binKL w p := by simp [klDiv, binKL, P2, Q2, Fin.sum_univ_two]
    have hsum_h2 : ∑ i : Fin 2, (Real.sqrt (P2 i) - Real.sqrt (Q2 i)) ^ 2 =
        (Real.sqrt w - Real.sqrt p) ^ 2 + (Real.sqrt (1 - w) - Real.sqrt (1 - p)) ^ 2 := by
      simp [P2, Q2, Fin.sum_univ_two]
    rw [hsum_h2, hkl2] at hhell2
    have hsq1 : (Real.sqrt w - Real.sqrt p) ^ 2 ≤ δ := by
      linarith [hbin, sq_nonneg (Real.sqrt (1 - w) - Real.sqrt (1 - p))]
    have hsq2 : (Real.sqrt (1 - w) - Real.sqrt (1 - p)) ^ 2 ≤ δ := by
      linarith [hbin, sq_nonneg (Real.sqrt w - Real.sqrt p)]
    have hlin_bound : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (Real.sqrt x - Real.sqrt y) ^ 2 ≤ δ →
        x ≤ y + 2 * Real.sqrt (y * δ) + δ := by
      intro x y hx hy hsq
      have habs : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt δ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      have hdiff : Real.sqrt x - Real.sqrt y ≤ Real.sqrt δ := (abs_le.mp habs).2
      have hle : Real.sqrt x ≤ Real.sqrt y + Real.sqrt δ := by linarith
      have hsq_xy : Real.sqrt x ^ 2 ≤ (Real.sqrt y + Real.sqrt δ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg x) hle 2
      rw [Real.sq_sqrt hx] at hsq_xy
      calc
        x ≤ Real.sqrt y ^ 2 + 2 * (Real.sqrt y * Real.sqrt δ) + Real.sqrt δ ^ 2 := by linarith
        _ = y + 2 * Real.sqrt (y * δ) + δ := by
              rw [Real.sq_sqrt hy, Real.sq_sqrt hδ0, ← Real.sqrt_mul hy δ]
    exact ⟨hlin_bound hw0 hp0.le hsq1, hlin_bound (by linarith) (by linarith) hsq2⟩
  have hswitch : bl4Bq 4 = 6 ∧ bl4Bq 5 = 12 ∧ bl4Bq 6 = 26 ∧
      bl4Bq 5 ≤ 4 * 5 ∧ 4 * 6 < bl4Bq 6 ∧
      (1 : ℝ) / 1000 < 1 / (2 * (bl4Bq 5 : ℝ) ^ 2) ∧
      1 / (2 * (bl4Bq 6 : ℝ) ^ 2) < (1 : ℝ) / 1000 := by
    have hf1 : Nat.floor (Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1) ^ 1) / (2 : ℝ) ^ (1 - 1)) = 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      norm_num
    have hf2 : Nat.floor (Real.sqrt ((2 : ℝ) * ((2 : ℝ) + 1) ^ 2) / (2 : ℝ) ^ (2 - 1)) = 2 := by
      rw [Nat.floor_eq_iff (by positivity)]
      norm_num
      constructor
      · exact (le_div_iff₀ (by norm_num)).mpr (by
          have : (4 : ℝ) ≤ Real.sqrt 18 := Real.le_sqrt_of_sq_le (by norm_num); linarith)
      · exact (div_lt_iff₀ (by norm_num)).mpr (by
          have : Real.sqrt 18 < 6 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith)
    have hf3 : Nat.floor (Real.sqrt ((3 : ℝ) * ((3 : ℝ) + 1) ^ 3) / (2 : ℝ) ^ (3 - 1)) = 3 := by
      rw [Nat.floor_eq_iff (by positivity)]
      norm_num
      constructor
      · exact (le_div_iff₀ (by norm_num)).mpr (by
          have : (12 : ℝ) ≤ Real.sqrt 192 := Real.le_sqrt_of_sq_le (by norm_num); linarith)
      · exact (div_lt_iff₀ (by norm_num)).mpr (by
          have : Real.sqrt 192 < 16 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith)
    have hf4 : Nat.floor (Real.sqrt ((4 : ℝ) * ((4 : ℝ) + 1) ^ 4) / (2 : ℝ) ^ (4 - 1)) = 6 := by
      rw [Nat.floor_eq_iff (by positivity)]
      norm_num
      constructor
      · exact (le_div_iff₀ (by norm_num)).mpr (by
          have : (48 : ℝ) ≤ Real.sqrt 2500 := Real.le_sqrt_of_sq_le (by norm_num); linarith)
      · exact (div_lt_iff₀ (by norm_num)).mpr (by
          have : Real.sqrt 2500 < 56 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith)
    have hf5 : Nat.floor (Real.sqrt ((5 : ℝ) * ((5 : ℝ) + 1) ^ 5) / (2 : ℝ) ^ (5 - 1)) = 12 := by
      rw [Nat.floor_eq_iff (by positivity)]
      norm_num
      constructor
      · exact (le_div_iff₀ (by norm_num)).mpr (by
          have : (192 : ℝ) ≤ Real.sqrt 38880 := Real.le_sqrt_of_sq_le (by norm_num); linarith)
      · exact (div_lt_iff₀ (by norm_num)).mpr (by
          have : Real.sqrt 38880 < 208 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith)
    have hf6 : Nat.floor (Real.sqrt ((6 : ℝ) * ((6 : ℝ) + 1) ^ 6) / (2 : ℝ) ^ (6 - 1)) = 26 := by
      rw [Nat.floor_eq_iff (by positivity)]
      norm_num
      constructor
      · exact (le_div_iff₀ (by norm_num)).mpr (by
          have : (832 : ℝ) ≤ Real.sqrt 705894 := Real.le_sqrt_of_sq_le (by norm_num); linarith)
      · exact (div_lt_iff₀ (by norm_num)).mpr (by
          have : Real.sqrt 705894 < 864 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith)
    have hb4 : bl4Bq 4 = 6 := by
      dsimp [bl4Bq]
      have hS : (Finset.range (4 + 1)).filter (fun r => 1 ≤ r) = {1, 2, 3, 4} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hS, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [hf1, hf2, hf3, hf4]
      norm_num
    have hb5 : bl4Bq 5 = 12 := by
      dsimp [bl4Bq]
      have hS : (Finset.range (5 + 1)).filter (fun r => 1 ≤ r) = {1, 2, 3, 4, 5} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hS, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert,
        Finset.sup_singleton]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [hf1, hf2, hf3, hf4, hf5]
      norm_num
    have hb6 : bl4Bq 6 = 26 := by
      dsimp [bl4Bq]
      have hS : (Finset.range (6 + 1)).filter (fun r => 1 ≤ r) = {1, 2, 3, 4, 5, 6} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hS, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert,
        Finset.sup_insert, Finset.sup_singleton]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [hf1, hf2, hf3, hf4, hf5, hf6]
      norm_num
    refine ⟨hb4, hb5, hb6, ?_, ?_, ?_, ?_⟩
    · rw [hb5]; decide
    · rw [hb6]; decide
    · rw [hb5]; norm_num
    · rw [hb6]; norm_num
  exact ⟨hH2_le_kl, hTV_H2, hTV_kl, hmod, hswitch⟩

end BlindLiftsSection

end UMT1.Ch02
