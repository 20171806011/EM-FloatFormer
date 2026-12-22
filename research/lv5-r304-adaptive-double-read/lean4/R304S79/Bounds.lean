import R304S79.Structure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# R304 S79 — Edge Charges, Bilinear Interpolation, and Infinite-Tail Affine Elimination

Faithful Lean 4.36.0 formalization of `supplements/proof79/bounds.md` (§1–§3):
- Unilateral edge charges `I_0, I_1` and global telescope zero-sum (`unilateral_edge_charge_bound`)
- Antisymmetric reciprocal pair zero-sum (`reciprocal_pair_sum_zero`)
- Delayed-primary / receiving-host transfer zero-sum (`delayed_host_sum_zero`)
- 2-site conditional expectation cancellation (`two_site_cond_expectation`)
- 7 × 7 piecewise-linear bilinear grid nonnegativity (`bilinear_grid_nonneg`)
- Infinite-tail affine elimination (`tail_pos_step`, `tail_neg_step`).
-/

namespace R304S79.Bounds

open scoped BigOperators
open R304S79.Structure

section ZeroSumAndEdgeCharges

/-- **Unilateral edge charge lower bound & telescope zero-sum** (`bounds.md` §1.2):
For a root with active unilateral users (`f0 h ≠ f1 h`), let `P` and `D` be the counts of active users
that are right and wrong at `x = 0`, and `t = P - D` the total error increment on flipping `x`.
Then the deductions `I₀, I₁` satisfy `I₀ ≥ a₀ t + b₀ (-t)_+` and `I₁ ≥ -a₁ t + b₁ (t)_+`,
while summing user credits minus source deductions across all directed edges vanishes identically. -/
theorem unilateral_edge_charge_bound {H : Type*} [Fintype H] [DecidableEq H]
    (u f0 f1 : H → Bool) (a0 b0 a1 b1 : ℝ) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) :
    let P := (Finset.univ.filter (fun h : H => f0 h ≠ f1 h ∧ u h = f0 h)).card
    let D := (Finset.univ.filter (fun h : H => f0 h ≠ f1 h ∧ u h ≠ f0 h)).card
    let t : ℝ := (P : ℝ) - (D : ℝ)
    let charge0 : H → ℝ := fun h => if f0 h ≠ f1 h then (if u h = f0 h then a0 else b0 - a0) else 0
    let charge1 : H → ℝ := fun h => if f0 h ≠ f1 h then (if u h = f1 h then a1 else b1 - a1) else 0
    (a0 * t + b0 * max (-t) 0 ≤ ∑ h : H, charge0 h) ∧
    (-a1 * t + b1 * max t 0 ≤ ∑ h : H, charge1 h) ∧
    (∀ {V : Type*} [Fintype V] (c : V → V → ℝ),
      ∑ v : V, ((∑ u' : V, c u' v) - ∑ w : V, c v w) = 0) := by
  intro P D t charge0 charge1
  let A_right := Finset.univ.filter (fun h : H => f0 h ≠ f1 h ∧ u h = f0 h)
  let A_wrong := Finset.univ.filter (fun h : H => f0 h ≠ f1 h ∧ u h ≠ f0 h)
  have hP_card : P = A_right.card := rfl
  have hD_card : D = A_wrong.card := rfl
  have hdisj : Disjoint A_right A_wrong := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [A_right, A_wrong, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1.2
  have hsum0 : ∑ h : H, charge0 h = a0 * (P : ℝ) + (b0 - a0) * (D : ℝ) := by
    have hsplit : ∀ h : H, charge0 h =
        (if h ∈ A_right then a0 else 0) + (if h ∈ A_wrong then b0 - a0 else 0) := by
      intro h
      simp only [charge0, A_right, A_wrong, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hact : f0 h ≠ f1 h
      · by_cases heq : u h = f0 h
        · simp [hact, heq]
        · simp [hact, heq]
      · simp [hact]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hP_card, hD_card]
    ring
  have hsum1 : ∑ h : H, charge1 h = a1 * (D : ℝ) + (b1 - a1) * (P : ℝ) := by
    have hsplit : ∀ h : H, charge1 h =
        (if h ∈ A_wrong then a1 else 0) + (if h ∈ A_right then b1 - a1 else 0) := by
      intro h
      simp only [charge1, A_right, A_wrong, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hact : f0 h ≠ f1 h
      · have hswap : u h = f1 h ↔ u h ≠ f0 h := by
          cases hu : u h <;> cases hf0 : f0 h <;> cases hf1 : f1 h <;> simp_all
        by_cases heq : u h = f0 h
        · have : u h ≠ f1 h := by rw [hswap]; exact not_not.mpr heq
          simp [hact, heq, this]
        · have : u h = f1 h := hswap.mpr heq
          simp [hact, heq, this]
      · simp [hact]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hP_card, hD_card]
    ring
  have hD_ge : max (-t) 0 ≤ (D : ℝ) := by
    apply max_le
    · have : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      dsimp [t]; linarith
    · exact Nat.cast_nonneg D
  have hP_ge : max t 0 ≤ (P : ℝ) := by
    apply max_le
    · have : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      dsimp [t]; linarith
    · exact Nat.cast_nonneg P
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum0]
    have hmul := mul_le_mul_of_nonneg_left hD_ge hb0
    have heq : a0 * (P : ℝ) + (b0 - a0) * (D : ℝ) = a0 * t + b0 * (D : ℝ) := by
      dsimp [t]; ring
    linarith
  · rw [hsum1]
    have hmul := mul_le_mul_of_nonneg_left hP_ge hb1
    have heq : a1 * (D : ℝ) + (b1 - a1) * (P : ℝ) = -a1 * t + b1 * (P : ℝ) := by
      dsimp [t]; ring
    linarith
  · intro V _ c
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    exact sub_self _

/-- **Reciprocal pair antisymmetric flows sum to zero** (`bounds.md` §1.3). -/
theorem reciprocal_pair_sum_zero {V : Type*} [Fintype V] (flow : V → V → ℝ)
    (hanti : ∀ u v : V, flow u v = -flow v u) :
    ∑ u : V, ∑ v : V, flow u v = 0 := by
  have h2 : (∑ u : V, ∑ v : V, flow u v) + (∑ u : V, ∑ v : V, flow u v) = 0 := by
    calc (∑ u : V, ∑ v : V, flow u v) + (∑ u : V, ∑ v : V, flow u v)
        = (∑ u : V, ∑ v : V, flow u v) + (∑ v : V, ∑ u : V, flow u v) := by
          congr 1; exact Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, (flow u v + flow v u) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => (Finset.sum_add_distrib).symm
      _ = ∑ u : V, ∑ v : V, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hanti u v]; ring
      _ = 0 := by simp
  linarith

/-- **Delayed-primary / receiving-host charge transfer sums to zero** (`bounds.md` §1.3). -/
theorem delayed_host_sum_zero {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset V) (host : V → V) (cost : V → ℝ) :
    ∑ v : V, ((if v ∈ L then cost v else 0) - ∑ d ∈ L, if host d = v then cost d else 0) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ v : V, if v ∈ L then cost v else 0) = ∑ d ∈ L, cost d := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (∑ v : V, ∑ d ∈ L, if host d = v then cost d else 0) = ∑ d ∈ L, cost d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  rw [h1, h2, sub_self]

end ZeroSumAndEdgeCharges

section TwoSiteAndBilinear

/-- Conditional 2-site core weight `K_{xy} = q^{x+y} r^{[x ≠ A_y] + [y ≠ B_x]}`. -/
noncomputable def K_pair (q r : ℝ) (A B : Bool → Bool) (x y : Bool) : ℝ :=
  (if x then q else 1) * (if y then q else 1) *
    (if x ≠ A y then r else 1) * (if y ≠ B x then r else 1)

lemma K_pair_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (A B : Bool → Bool) (x y : Bool) :
    0 < K_pair q r A B x y := by
  unfold K_pair
  cases x <;> cases y <;> cases A true <;> cases A false <;> cases B true <;> cases B false <;>
    simp <;> positivity

lemma K_pair_symm (q r : ℝ) (A B : Bool → Bool) (x y : Bool) :
    K_pair q r A B x y = K_pair q r B A y x := by
  unfold K_pair
  ring

/-- Conditional Bernoulli parameter `p_i = r^i / (1 + r^i)`. -/
noncomputable def p_of_int (r : ℝ) (i : ℤ) : ℝ :=
  r ^ i / (1 + r ^ i)

lemma p_of_int_bounds {r : ℝ} (hr : 0 < r) (i : ℤ) :
    0 < p_of_int r i ∧ p_of_int r i < 1 := by
  have hri : 0 < r ^ i := zpow_pos hr i
  have hden : 0 < 1 + r ^ i := by linarith
  exact ⟨div_pos hri hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Conditional denominator `D_{AB s}(p) = (1 - p) K_{0 s} + p K_{1 s}`. -/
noncomputable def D_AB (q r : ℝ) (A B : Bool → Bool) (s : Bool) (p : ℝ) : ℝ :=
  (1 - p) * K_pair q r A B false s + p * K_pair q r A B true s

lemma D_AB_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (A B : Bool → Bool) (s : Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < D_AB q r A B s p := by
  unfold D_AB
  have hk0 := K_pair_pos hq hr A B false s
  have hk1 := K_pair_pos hq hr A B true s
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rcases hp0.eq_or_lt with rfl | hp_pos
  · linarith
  · have : 0 ≤ (1 - p) * K_pair q r A B false s := mul_nonneg h1p hk0.le
    have : 0 < p * K_pair q r A B true s := mul_pos hp_pos hk1
    linarith

/-- **2-site conditional expectation and exact `D` cancellation** (`bounds.md` §2, `SPEC.md` §4.3):
With `C_{xy} = U_{AB y}(p_a) / D_{AB y}(p_a)` and `C_{yx} = U_{BA x}(p_b) / D_{BA x}(p_b)`,
the denominator `D` cancels identically, so the conditional expectation of `C_{xy} + C_{yx}`
equals the bilinear numerator over a strictly positive normalizing denominator. -/
theorem two_site_cond_expectation {q r w_ext : ℝ} (hq : 0 < q) (hr : 0 < r) (hw : 0 < w_ext)
    (A B : Bool → Bool) (a b : ℤ) (U_AB U_BA : Bool → ℝ → ℝ) :
    let p_a := p_of_int r a
    let p_b := p_of_int r b
    let C_x : Bool → ℝ := fun y => U_AB y p_a / D_AB q r A B y p_a
    let C_y : Bool → ℝ := fun x => U_BA x p_b / D_AB q r B A x p_b
    let w_cond : Bool × Bool → ℝ := fun xy =>
      w_ext * K_pair q r A B xy.1 xy.2 * (if xy.1 then r ^ a else 1) * (if xy.2 then r ^ b else 1)
    let Z_cond := ∑ xy : Bool × Bool, w_cond xy
    0 < Z_cond ∧
      (∀ y, 0 < D_AB q r A B y p_a) ∧
      (∀ x, 0 < D_AB q r B A x p_b) ∧
      (∑ xy : Bool × Bool, w_cond xy * (C_x xy.2 + C_y xy.1)) / Z_cond =
        (w_ext * ((1 + r ^ a) * (1 + r ^ b)) *
          ((1 - p_b) * U_AB false p_a + p_b * U_AB true p_a +
           (1 - p_a) * U_BA false p_b + p_a * U_BA true p_b)) / Z_cond := by
  intro p_a p_b C_x C_y w_cond Z_cond
  have hpa := p_of_int_bounds hr a
  have hpb := p_of_int_bounds hr b
  have hDa : ∀ y, 0 < D_AB q r A B y p_a := fun y => D_AB_pos hq hr A B y hpa.1.le hpa.2.le
  have hDb : ∀ x, 0 < D_AB q r B A x p_b := fun x => D_AB_pos hq hr B A x hpb.1.le hpb.2.le
  have hra_pos : 0 < r ^ a := zpow_pos hr a
  have hrb_pos : 0 < r ^ b := zpow_pos hr b
  have h1ra : 0 < 1 + r ^ a := by linarith
  have h1rb : 0 < 1 + r ^ b := by linarith
  have hw_pos : ∀ xy : Bool × Bool, 0 < w_cond xy := fun xy => by
    dsimp [w_cond]
    have hK := K_pair_pos hq hr A B xy.1 xy.2
    cases xy.1 <;> cases xy.2 <;> simp <;> positivity
  have hZ_pos : 0 < Z_cond := Finset.sum_pos (fun xy _ => hw_pos xy) ⟨(false, false), Finset.mem_univ _⟩
  refine ⟨hZ_pos, hDa, hDb, ?_⟩
  congr 1
  have h_ite_a : ∀ x : Bool, (if x then r ^ a else 1) = (1 + r ^ a) * (if x then p_a else 1 - p_a) := by
    intro x
    cases x <;> dsimp [p_a, p_of_int] <;> field_simp [h1ra.ne'] <;> ring
  have h_ite_b : ∀ y : Bool, (if y then r ^ b else 1) = (1 + r ^ b) * (if y then p_b else 1 - p_b) := by
    intro y
    cases y <;> dsimp [p_b, p_of_int] <;> field_simp [h1rb.ne'] <;> ring
  have hCx_sum : (∑ xy : Bool × Bool, w_cond xy * C_x xy.2) =
      w_ext * ((1 + r ^ a) * (1 + r ^ b)) * ((1 - p_b) * U_AB false p_a + p_b * U_AB true p_a) := by
    rw [Fintype.sum_prod_type_right]
    have hy_term : ∀ y : Bool, (∑ x : Bool, w_cond (x, y) * C_x y) =
        w_ext * ((1 + r ^ a) * (1 + r ^ b)) * ((if y then p_b else 1 - p_b) * U_AB y p_a) := by
      intro y
      rw [Fintype.sum_bool]
      simp only [w_cond, h_ite_a, h_ite_b, C_x]
      have hDy := hDa y
      have hD_def : D_AB q r A B y p_a = (1 - p_a) * K_pair q r A B false y + p_a * K_pair q r A B true y := rfl
      calc w_ext * K_pair q r A B true y * ((1 + r ^ a) * p_a) * ((1 + r ^ b) * (if y then p_b else 1 - p_b)) *
              (U_AB y p_a / D_AB q r A B y p_a) +
            w_ext * K_pair q r A B false y * ((1 + r ^ a) * (1 - p_a)) * ((1 + r ^ b) * (if y then p_b else 1 - p_b)) *
              (U_AB y p_a / D_AB q r A B y p_a)
          = w_ext * ((1 + r ^ a) * (1 + r ^ b)) * (if y then p_b else 1 - p_b) *
              (((1 - p_a) * K_pair q r A B false y + p_a * K_pair q r A B true y) *
                (U_AB y p_a / D_AB q r A B y p_a)) := by ring
        _ = w_ext * ((1 + r ^ a) * (1 + r ^ b)) * ((if y then p_b else 1 - p_b) * U_AB y p_a) := by
            rw [← hD_def]
            field_simp [hDy.ne']
    simp_rw [hy_term, ← Finset.mul_sum, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hCy_sum : (∑ xy : Bool × Bool, w_cond xy * C_y xy.1) =
      w_ext * ((1 + r ^ a) * (1 + r ^ b)) * ((1 - p_a) * U_BA false p_b + p_a * U_BA true p_b) := by
    rw [Fintype.sum_prod_type]
    have hx_term : ∀ x : Bool, (∑ y : Bool, w_cond (x, y) * C_y x) =
        w_ext * ((1 + r ^ a) * (1 + r ^ b)) * ((if x then p_a else 1 - p_a) * U_BA x p_b) := by
      intro x
      rw [Fintype.sum_bool]
      simp only [w_cond, h_ite_a, h_ite_b, C_y]
      have hDx := hDb x
      have hD_def : D_AB q r B A x p_b = (1 - p_b) * K_pair q r B A false x + p_b * K_pair q r B A true x := rfl
      rw [K_pair_symm q r A B x true, K_pair_symm q r A B x false]
      calc w_ext * K_pair q r B A true x * ((1 + r ^ a) * (if x then p_a else 1 - p_a)) * ((1 + r ^ b) * p_b) *
              (U_BA x p_b / D_AB q r B A x p_b) +
            w_ext * K_pair q r B A false x * ((1 + r ^ a) * (if x then p_a else 1 - p_a)) * ((1 + r ^ b) * (1 - p_b)) *
              (U_BA x p_b / D_AB q r B A x p_b)
          = w_ext * ((1 + r ^ a) * (1 + r ^ b)) * (if x then p_a else 1 - p_a) *
              (((1 - p_b) * K_pair q r B A false x + p_b * K_pair q r B A true x) *
                (U_BA x p_b / D_AB q r B A x p_b)) := by ring
        _ = w_ext * ((1 + r ^ a) * (1 + r ^ b)) * ((if x then p_a else 1 - p_a) * U_BA x p_b) := by
            rw [← hD_def]
            field_simp [hDx.ne']
    simp_rw [hx_term, ← Finset.mul_sum, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hsplit : (∑ xy : Bool × Bool, w_cond xy * (C_x xy.2 + C_y xy.1)) =
      (∑ xy : Bool × Bool, w_cond xy * C_x xy.2) + ∑ xy : Bool × Bool, w_cond xy * C_y xy.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xy _ => by ring
  rw [hsplit, hCx_sum, hCy_sum]
  ring

/-- Predicate asserting that `U : ℝ → ℝ` is affine on each of the 6 intervals `[g (i+1), g i]`
defined by a 7-node decreasing grid `g : Fin 7 → ℝ`. -/
def PiecewiseLinearOn7 (g : Fin 7 → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ (i : Fin 6) (t : ℝ), 0 ≤ t → t ≤ 1 →
    U ((1 - t) * g i.succ + t * g i.castSucc) =
      (1 - t) * U (g i.succ) + t * U (g i.castSucc)

private lemma mem_unit_interval_grid7 {g : Fin 7 → ℝ}
    (hg0 : g 0 = 1) (hg6 : g 6 = 0)
    (hg_mono : ∀ i : Fin 6, g i.succ ≤ g i.castSucc)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (i : Fin 6) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) * g i.succ + t * g i.castSucc := by
  have seg_decomp : ∀ (i : Fin 6), g i.succ ≤ p → p ≤ g i.castSucc →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) * g i.succ + t * g i.castSucc := by
    intro i hlo hhi
    by_cases heq : g i.castSucc = g i.succ
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have hp_eq : p = g i.succ := by linarith
      simp [hp_eq]
    · have hdiff : 0 < g i.castSucc - g i.succ :=
        lt_of_le_of_ne (sub_nonneg.mpr (hg_mono i)) (Ne.symm (sub_ne_zero.mpr heq))
      refine ⟨(p - g i.succ) / (g i.castSucc - g i.succ),
        div_nonneg (sub_nonneg.mpr hlo) hdiff.le,
        (div_le_one hdiff).mpr (by linarith), ?_⟩
      field_simp [hdiff.ne']
      ring
  by_cases h1 : g 1 ≤ p
  · rcases seg_decomp 0 h1 (by simpa [hg0] using hp1) with ⟨t, ht0, ht1, hpt⟩
    exact ⟨0, t, ht0, ht1, hpt⟩
  · by_cases h2 : g 2 ≤ p
    · rcases seg_decomp 1 h2 (le_of_not_ge h1) with ⟨t, ht0, ht1, hpt⟩
      exact ⟨1, t, ht0, ht1, hpt⟩
    · by_cases h3 : g 3 ≤ p
      · rcases seg_decomp 2 h3 (le_of_not_ge h2) with ⟨t, ht0, ht1, hpt⟩
        exact ⟨2, t, ht0, ht1, hpt⟩
      · by_cases h4 : g 4 ≤ p
        · rcases seg_decomp 3 h4 (le_of_not_ge h3) with ⟨t, ht0, ht1, hpt⟩
          exact ⟨3, t, ht0, ht1, hpt⟩
        · by_cases h5 : g 5 ≤ p
          · rcases seg_decomp 4 h5 (le_of_not_ge h4) with ⟨t, ht0, ht1, hpt⟩
            exact ⟨4, t, ht0, ht1, hpt⟩
          · rcases seg_decomp 5 (by simpa [hg6] using hp0) (le_of_not_ge h5) with ⟨t, ht0, ht1, hpt⟩
            exact ⟨5, t, ht0, ht1, hpt⟩

/-- **Bilinear 7 × 7 grid nonnegativity** (`bounds.md` §2, `SPEC.md` §4.3):
If the bilinear numerator `(1 - w) U_{AB 0}(p) + w U_{AB 1}(p) + (1 - p) U_{BA 0}(w) + p U_{BA 1}(w)`
of piecewise-linear functions on the 7-node grid `g` (`1 = g_0 ≥ ... ≥ g_6 = 0`) is nonnegative at all
`7 × 7` grid node pairs `(g_i, g_j)`, then it is nonnegative for all `(p, w) ∈ [0, 1]^2`. -/
theorem bilinear_grid_nonneg (g : Fin 7 → ℝ) (hg0 : g 0 = 1) (hg6 : g 6 = 0)
    (hg_mono : ∀ i : Fin 6, g i.succ ≤ g i.castSucc)
    (U_AB0 U_AB1 U_BA0 U_BA1 : ℝ → ℝ)
    (hPL0 : PiecewiseLinearOn7 g U_AB0) (hPL1 : PiecewiseLinearOn7 g U_AB1)
    (hPL2 : PiecewiseLinearOn7 g U_BA0) (hPL3 : PiecewiseLinearOn7 g U_BA1)
    (hnodes : ∀ i j : Fin 7,
      0 ≤ (1 - g j) * U_AB0 (g i) + g j * U_AB1 (g i) +
          (1 - g i) * U_BA0 (g j) + g i * U_BA1 (g j)) :
    ∀ p w : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 ≤ (1 - w) * U_AB0 p + w * U_AB1 p + (1 - p) * U_BA0 w + p * U_BA1 w := by
  intro p w hp0 hp1 hw0 hw1
  rcases mem_unit_interval_grid7 hg0 hg6 hg_mono hp0 hp1 with ⟨i, t, ht0, ht1, rfl⟩
  rcases mem_unit_interval_grid7 hg0 hg6 hg_mono hw0 hw1 with ⟨j, s, hs0, hs1, rfl⟩
  rw [hPL0 i t ht0 ht1, hPL1 i t ht0 ht1, hPL2 j s hs0 hs1, hPL3 j s hs0 hs1]
  let B := fun x y : ℝ => (1 - y) * U_AB0 x + y * U_AB1 x + (1 - x) * U_BA0 y + x * U_BA1 y
  have hid :
      (1 - ((1 - s) * g j.succ + s * g j.castSucc)) * ((1 - t) * U_AB0 (g i.succ) + t * U_AB0 (g i.castSucc)) +
      ((1 - s) * g j.succ + s * g j.castSucc) * ((1 - t) * U_AB1 (g i.succ) + t * U_AB1 (g i.castSucc)) +
      (1 - ((1 - t) * g i.succ + t * g i.castSucc)) * ((1 - s) * U_BA0 (g j.succ) + s * U_BA0 (g j.castSucc)) +
      ((1 - t) * g i.succ + t * g i.castSucc) * ((1 - s) * U_BA1 (g j.succ) + s * U_BA1 (g j.castSucc)) =
      (1 - t) * (1 - s) * B (g i.succ) (g j.succ) +
      (1 - t) * s * B (g i.succ) (g j.castSucc) +
      t * (1 - s) * B (g i.castSucc) (g j.succ) +
      t * s * B (g i.castSucc) (g j.castSucc) := by
    dsimp [B]; ring
  rw [hid]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hc00 : 0 ≤ (1 - t) * (1 - s) * B (g i.succ) (g j.succ) :=
    mul_nonneg (mul_nonneg h1t h1s) (hnodes i.succ j.succ)
  have hc01 : 0 ≤ (1 - t) * s * B (g i.succ) (g j.castSucc) :=
    mul_nonneg (mul_nonneg h1t hs0) (hnodes i.succ j.castSucc)
  have hc10 : 0 ≤ t * (1 - s) * B (g i.castSucc) (g j.succ) :=
    mul_nonneg (mul_nonneg ht0 h1s) (hnodes i.castSucc j.succ)
  have hc11 : 0 ≤ t * s * B (g i.castSucc) (g j.castSucc) :=
    mul_nonneg (mul_nonneg ht0 hs0) (hnodes i.castSucc j.castSucc)
  linarith

end TwoSiteAndBilinear

section InfiniteTailElimination

/-- Combined local upper bound numerator `F(t)` (`bounds.md` §3). -/
noncomputable def F_tail (V0 V1 a0 b0 a1 b1 τ r : ℝ) (C : ℤ → ℝ) (t : ℤ) : ℝ :=
  V0 - a0 * (t : ℝ) - b0 * max (-(t : ℝ)) 0 +
    τ * r ^ t * (V1 + a1 * (t : ℝ) - b1 * max (t : ℝ) 0) +
    (1 + τ * r ^ t) * C t

private lemma nat_mul_pow_le_self {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2) :
    ∀ j : ℕ, 1 ≤ j → (j : ℝ) * r ^ j ≤ r
  | 0, hj => (Nat.not_succ_le_zero 0 hj).elim
  | 1, _ => by simp
  | j + 2, _ => by
      have ih := nat_mul_pow_le_self hr0 hrhalf (j + 1) (Nat.le_add_left 1 j)
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      have hstep : ((j + 2 : ℕ) : ℝ) * r ^ (j + 2) ≤ ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := by
        have hratio : ((j + 2 : ℕ) : ℝ) * r ≤ ((j + 1 : ℕ) : ℝ) := by
          push_cast
          nlinarith
        have hpow_nonneg : 0 ≤ r ^ (j + 1) := pow_nonneg hr0 (j + 1)
        calc ((j + 2 : ℕ) : ℝ) * r ^ (j + 2)
            = (((j + 2 : ℕ) : ℝ) * r) * r ^ (j + 1) := by rw [pow_succ']; ring
          _ ≤ ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := mul_le_mul_of_nonneg_right hratio hpow_nonneg
      exact hstep.trans ih

lemma p_of_int_pos_tail {r R_H : ℝ} (hr0 : 0 < r) (hrRH : r ≤ R_H) (hRH : R_H < 1)
    {a : ℤ} (ha : (2 : ℤ) ≤ a) :
    0 ≤ p_of_int r a ∧ p_of_int r a ≤ R_H ^ 2 / (1 + R_H ^ 2) := by
  have hr1 : r < 1 := lt_of_le_of_lt hrRH hRH
  have hRH0 : 0 < R_H := lt_of_lt_of_le hr0 hrRH
  let k : ℕ := (a - 2).toNat
  have ha_eq : a = 2 + (k : ℤ) := by omega
  have hrk_le : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hra_le : r ^ a ≤ R_H ^ 2 := by
    rw [ha_eq, zpow_add₀ hr0.ne', zpow_natCast]
    have hr2 : r ^ (2 : ℤ) = r ^ 2 := by norm_cast
    have hr2_le : r ^ 2 ≤ R_H ^ 2 := sq_le_sq' (by linarith) hrRH
    calc r ^ (2 : ℤ) * r ^ k = r ^ 2 * r ^ k := by rw [hr2]
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hrk_le (sq_nonneg r)
      _ = r ^ 2 := mul_one _
      _ ≤ R_H ^ 2 := hr2_le
  have hra_pos : 0 < r ^ a := zpow_pos hr0 a
  have hden1 : 0 < 1 + r ^ a := by linarith
  have hden2 : 0 < 1 + R_H ^ 2 := by positivity
  refine ⟨(p_of_int_bounds hr0 a).1.le, ?_⟩
  unfold p_of_int
  rw [div_le_div_iff₀ hden1 hden2]
  linarith

lemma p_of_int_neg_tail {r R_H : ℝ} (hr0 : 0 < r) (hrRH : r ≤ R_H) (hRH : R_H < 1)
    {a : ℤ} (ha : a ≤ (-2 : ℤ)) :
    R_H ^ (-2 : ℤ) / (1 + R_H ^ (-2 : ℤ)) ≤ p_of_int r a ∧ p_of_int r a ≤ 1 := by
  have hr1 : r < 1 := lt_of_le_of_lt hrRH hRH
  have hRH0 : 0 < R_H := lt_of_lt_of_le hr0 hrRH
  let k : ℕ := (-a - 2).toNat
  have ha_eq : -a = 2 + (k : ℤ) := by omega
  have hrk_le : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hrneg_le : r ^ (-a) ≤ R_H ^ 2 := by
    rw [ha_eq, zpow_add₀ hr0.ne', zpow_natCast]
    have hr2 : r ^ (2 : ℤ) = r ^ 2 := by norm_cast
    have hr2_le : r ^ 2 ≤ R_H ^ 2 := sq_le_sq' (by linarith) hrRH
    calc r ^ (2 : ℤ) * r ^ k = r ^ 2 * r ^ k := by rw [hr2]
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hrk_le (sq_nonneg r)
      _ = r ^ 2 := mul_one _
      _ ≤ R_H ^ 2 := hr2_le
  have hra_ge : R_H ^ (-2 : ℤ) ≤ r ^ a := by
    have hinv_a : r ^ a = (r ^ (-a))⁻¹ := by
      have := zpow_neg r (-a)
      simpa using this.symm
    have hinv_RH : R_H ^ (-2 : ℤ) = (R_H ^ 2)⁻¹ := by
      have := zpow_neg R_H (2 : ℕ)
      simpa using this
    rw [hinv_a, hinv_RH]
    have hpos : 0 < r ^ (-a) := zpow_pos hr0 (-a)
    rw [inv_le_inv₀ (by positivity) hpos]
    exact hrneg_le
  have hRH2_pos : 0 < R_H ^ (-2 : ℤ) := zpow_pos hRH0 (-2)
  have hra_pos : 0 < r ^ a := zpow_pos hr0 a
  have hden1 : 0 < 1 + R_H ^ (-2 : ℤ) := by linarith
  have hden2 : 0 < 1 + r ^ a := by linarith
  refine ⟨?_, (p_of_int_bounds hr0 a).2.le⟩
  unfold p_of_int
  rw [div_le_div_iff₀ hden1 hden2]
  linarith

/-- **Shift & end-segment affine derivation (`bounds.md` §3.1, `SPEC.md` §4.3)**:
Under `a = t + d_e` with `|d_e| ≤ 2`, `0 < r ≤ R_H < 1/2`, `M ≥ 4`, and `PiecewiseLinearOn7 g U_ABy`
with `g 0 = 1`, `g 1 = R_H^(-2)/(1+R_H^(-2))`, `g 5 = R_H^2/(1+R_H^2)`, `g 6 = 0`,
`p_of_int r (t + d_e)` lies in the end segment `[0, g 5]` for `t ≥ M` and `[g 1, 1]` for `t ≤ -M`.
Together with `τ r^t = (K_{1s}/K_{0s}) r^{t+d_e}`, `(1 + τ r^t) C(t)` is affine in `r^j` on the
positive tail (`t = M + j`) and `((1 + τ r^t)/(τ r^t)) C(t)` is affine in `r^j` on the negative
tail (`t = -(M + j)`). -/
theorem two_site_tail_affine_of_grid7 (q r R_H τ : ℝ)
    (hq : 0 < q) (hr0 : 0 < r) (hrRH : r ≤ R_H) (hRH_half : R_H < 1 / 2) (hτ : 0 < τ)
    (A B : Bool → Bool) (s : Bool) (d_e : ℤ) (hd_lo : -2 ≤ d_e) (hd_hi : d_e ≤ 2)
    (g : Fin 7 → ℝ) (hg0 : g 0 = 1)
    (hg1 : g 1 = R_H ^ (-2 : ℤ) / (1 + R_H ^ (-2 : ℤ)))
    (hg5 : g 5 = R_H ^ 2 / (1 + R_H ^ 2)) (hg6 : g 6 = 0)
    (U_ABy : ℝ → ℝ) (hPL : PiecewiseLinearOn7 g U_ABy)
    (M : ℕ) (hM_ge : 4 ≤ M)
    (htau_ratio : ∀ t : ℤ, τ * r ^ t = (K_pair q r A B true s / K_pair q r A B false s) * r ^ (t + d_e)) :
    let C : ℤ → ℝ := fun t => U_ABy (p_of_int r (t + d_e)) / D_AB q r A B s (p_of_int r (t + d_e))
    (∀ j : ℕ, (1 + τ * r ^ ((M + j : ℕ) : ℤ)) * C (M + j : ℕ) =
      (1 - r ^ j) * (U_ABy 0 / D_AB q r A B s 0) + r ^ j * ((1 + τ * r ^ (M : ℤ)) * C M)) ∧
    (∀ j : ℕ, ((1 + τ * r ^ (-((M + j : ℕ) : ℤ))) / (τ * r ^ (-((M + j : ℕ) : ℤ)))) * C (-((M + j : ℕ) : ℤ)) =
      (1 - r ^ j) * (U_ABy 1 / D_AB q r A B s 1) +
        r ^ j * (((1 + τ * r ^ (-(M : ℤ))) / (τ * r ^ (-(M : ℤ)))) * C (-(M : ℤ)))) := by
  intro C
  have hRH0 : 0 < R_H := lt_of_lt_of_le hr0 hrRH
  have hRH1 : R_H < 1 := by linarith
  have hK0_pos : 0 < K_pair q r A B false s := K_pair_pos hq hr0 A B false s
  have hK1_pos : 0 < K_pair q r A B true s := K_pair_pos hq hr0 A B true s
  have hg5_pos : 0 < g 5 := by
    rw [hg5]
    exact div_pos (sq_pos_of_pos hRH0) (by positivity)
  have hg1_lt : g 1 < 1 := by
    rw [hg1]
    have hRH2 : 0 < R_H ^ (-2 : ℤ) := zpow_pos hRH0 (-2)
    rw [div_lt_one (by linarith)]
    linarith
  have h1g1_pos : 0 < 1 - g 1 := sub_pos.mpr hg1_lt
  have hpos_eval : ∀ t : ℤ, (4 : ℤ) ≤ t →
      (1 + τ * r ^ t) * C t =
        (U_ABy 0 + (U_ABy 0 + (U_ABy (g 5) - U_ABy 0) / g 5) * r ^ (t + d_e)) /
          K_pair q r A B false s := by
    intro t ht
    have ha : (2 : ℤ) ≤ t + d_e := by omega
    have hpb := p_of_int_pos_tail hr0 hrRH hRH1 ha
    have hp_le : p_of_int r (t + d_e) ≤ g 5 := by rw [hg5]; exact hpb.2
    let u : ℝ := p_of_int r (t + d_e) / g 5
    have hu0 : 0 ≤ u := div_nonneg hpb.1 hg5_pos.le
    have hu1 : u ≤ 1 := (div_le_one hg5_pos).mpr hp_le
    have hcomb : (1 - u) * g (5 : Fin 6).succ + u * g (5 : Fin 6).castSucc = p_of_int r (t + d_e) := by
      have hsucc : (5 : Fin 6).succ = 6 := rfl
      have hcast : (5 : Fin 6).castSucc = 5 := rfl
      rw [hsucc, hcast, hg6]
      dsimp [u]
      field_simp [hg5_pos.ne']
      ring
    have hU := hPL 5 u hu0 hu1
    have hsucc : (5 : Fin 6).succ = 6 := rfl
    have hcast : (5 : Fin 6).castSucc = 5 := rfl
    rw [hcomb, hsucc, hcast, hg6] at hU
    have hU_lin : U_ABy (p_of_int r (t + d_e)) =
        U_ABy 0 + ((U_ABy (g 5) - U_ABy 0) / g 5) * p_of_int r (t + d_e) := by
      rw [hU]
      dsimp [u]
      field_simp [hg5_pos.ne']
      ring
    have hra_pos : 0 < r ^ (t + d_e) := zpow_pos hr0 (t + d_e)
    have h1ra : 0 < 1 + r ^ (t + d_e) := by linarith
    have hK_den : 0 < K_pair q r A B false s + K_pair q r A B true s * r ^ (t + d_e) := by
      have : 0 < K_pair q r A B true s * r ^ (t + d_e) := mul_pos hK1_pos hra_pos
      linarith
    have hD_rw : D_AB q r A B s (p_of_int r (t + d_e)) =
        (K_pair q r A B false s + K_pair q r A B true s * r ^ (t + d_e)) / (1 + r ^ (t + d_e)) := by
      dsimp [D_AB, p_of_int]
      field_simp [h1ra.ne']
      ring
    dsimp [C]
    rw [htau_ratio t, hU_lin, hD_rw]
    dsimp [p_of_int]
    field_simp [hK0_pos.ne', h1ra.ne', hK_den.ne', hg5_pos.ne']
    ring
  have hneg_eval : ∀ t : ℤ, t ≤ (-4 : ℤ) →
      ((1 + τ * r ^ t) / (τ * r ^ t)) * C t =
        (U_ABy 1 + (U_ABy 1 - (U_ABy 1 - U_ABy (g 1)) / (1 - g 1)) * r ^ (-(t + d_e))) /
          K_pair q r A B true s := by
    intro t ht
    have ha : t + d_e ≤ (-2 : ℤ) := by omega
    have hpb := p_of_int_neg_tail hr0 hrRH hRH1 ha
    have hg1_le : g 1 ≤ p_of_int r (t + d_e) := by rw [hg1]; exact hpb.1
    let u : ℝ := (p_of_int r (t + d_e) - g 1) / (1 - g 1)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hg1_le) h1g1_pos.le
    have hu1 : u ≤ 1 := (div_le_one h1g1_pos).mpr (by linarith [hpb.2])
    have hcomb : (1 - u) * g (0 : Fin 6).succ + u * g (0 : Fin 6).castSucc = p_of_int r (t + d_e) := by
      have hsucc : (0 : Fin 6).succ = 1 := rfl
      have hcast : (0 : Fin 6).castSucc = 0 := rfl
      rw [hsucc, hcast, hg0]
      dsimp [u]
      field_simp [h1g1_pos.ne']
      ring
    have hU := hPL 0 u hu0 hu1
    have hsucc : (0 : Fin 6).succ = 1 := rfl
    have hcast : (0 : Fin 6).castSucc = 0 := rfl
    rw [hcomb, hsucc, hcast, hg0] at hU
    have hU_lin : U_ABy (p_of_int r (t + d_e)) =
        U_ABy 1 - ((U_ABy 1 - U_ABy (g 1)) / (1 - g 1)) * (1 - p_of_int r (t + d_e)) := by
      rw [hU]
      dsimp [u]
      field_simp [h1g1_pos.ne']
      ring
    have hra_pos : 0 < r ^ (t + d_e) := zpow_pos hr0 (t + d_e)
    have h1ra : 0 < 1 + r ^ (t + d_e) := by linarith
    have hK_den : 0 < K_pair q r A B false s + K_pair q r A B true s * r ^ (t + d_e) := by
      have : 0 < K_pair q r A B true s * r ^ (t + d_e) := mul_pos hK1_pos hra_pos
      linarith
    have hD_rw : D_AB q r A B s (p_of_int r (t + d_e)) =
        (K_pair q r A B false s + K_pair q r A B true s * r ^ (t + d_e)) / (1 + r ^ (t + d_e)) := by
      dsimp [D_AB, p_of_int]
      field_simp [h1ra.ne']
      ring
    have hτ_pos : 0 < (K_pair q r A B true s / K_pair q r A B false s) * r ^ (t + d_e) :=
      mul_pos (div_pos hK1_pos hK0_pos) hra_pos
    have hneg_pow : r ^ (-(t + d_e)) = (r ^ (t + d_e))⁻¹ := zpow_neg r (t + d_e)
    dsimp [C]
    rw [htau_ratio t, hU_lin, hD_rw, hneg_pow]
    dsimp [p_of_int]
    field_simp [hK0_pos.ne', hK1_pos.ne', hra_pos.ne', h1ra.ne', hK_den.ne', h1g1_pos.ne', hτ_pos.ne']
    ring
  constructor
  · intro j
    have htM : (4 : ℤ) ≤ (M : ℤ) := by omega
    have htMj : (4 : ℤ) ≤ ((M + j : ℕ) : ℤ) := by omega
    rw [hpos_eval _ htMj, hpos_eval _ htM]
    have hpow : r ^ (((M + j : ℕ) : ℤ) + d_e) = r ^ j * r ^ ((M : ℤ) + d_e) := by
      have hexp : (((M + j : ℕ) : ℤ) + d_e) = (j : ℤ) + ((M : ℤ) + d_e) := by omega
      rw [hexp, zpow_add₀ hr0.ne', zpow_natCast]
    have hD0 : D_AB q r A B s 0 = K_pair q r A B false s := by simp [D_AB]
    rw [hpow, hD0]
    ring
  · intro j
    have htM : -(M : ℤ) ≤ (-4 : ℤ) := by omega
    have htMj : -((M + j : ℕ) : ℤ) ≤ (-4 : ℤ) := by omega
    rw [hneg_eval _ htMj, hneg_eval _ htM]
    have hpow : r ^ (-(-((M + j : ℕ) : ℤ) + d_e)) = r ^ j * r ^ (-(-(M : ℤ) + d_e)) := by
      have hexp : -(-((M + j : ℕ) : ℤ) + d_e) = (j : ℤ) + -(-(M : ℤ) + d_e) := by omega
      rw [hexp, zpow_add₀ hr0.ne', zpow_natCast]
    have hD1 : D_AB q r A B s 1 = K_pair q r A B true s := by simp [D_AB]
    rw [hpow, hD1]
    ring

/-- **Positive infinite-tail affine elimination** (`bounds.md` §3.1, `SPEC.md` §4.3):
For general threshold `U : ℝ`, if `F(M)/(1 + τ r^M) ≤ U`, `(1 + τ r^t) C(t)` is affine in `r^t`
for `t = M + j` (`j ≥ 0`) with intercept `C_+`, and `V₀ + C_+ - M a₀ + τ a₁ r^{M+1}/(1 - r) ≤ U`,
then `F(M + j)/(1 + τ r^{M+j}) ≤ U` for all `j : ℕ`. -/
theorem tail_pos_step (V0 V1 a0 b0 a1 b1 τ r C_pos U : ℝ) (C : ℤ → ℝ) (M : ℕ)
    (hr0 : 0 < r) (hrhalf : r < 1 / 2) (hτ : 0 < τ)
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (hM : F_tail V0 V1 a0 b0 a1 b1 τ r C M / (1 + τ * r ^ (M : ℤ)) ≤ U)
    (htail : V0 + C_pos - (M : ℝ) * a0 + τ * a1 * (r ^ (M + 1) / (1 - r)) ≤ U)
    (hC_aff : ∀ j : ℕ, (1 + τ * r ^ ((M + j : ℕ) : ℤ)) * C (M + j : ℕ) =
      (1 - r ^ j) * C_pos + r ^ j * ((1 + τ * r ^ (M : ℤ)) * C M)) :
    ∀ j : ℕ,
      F_tail V0 V1 a0 b0 a1 b1 τ r C (M + j : ℕ) / (1 + τ * r ^ ((M + j : ℕ) : ℤ)) ≤ U := by
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hM
  have hr1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hrj_pos : 0 < r ^ j := pow_pos hr0 j
  have hden_pos : ∀ k : ℤ, 0 < 1 + τ * r ^ k := fun k => by
    have : 0 < τ * r ^ k := mul_pos hτ (zpow_pos hr0 k)
    linarith
  have hG_M : F_tail V0 V1 a0 b0 a1 b1 τ r C M - (1 + τ * r ^ (M : ℤ)) * U ≤ 0 := by
    have hdenM := hden_pos M
    rw [div_le_iff₀ hdenM] at hM
    linarith
  have h_diff_le :
      (F_tail V0 V1 a0 b0 a1 b1 τ r C (M + j : ℕ) - (1 + τ * r ^ ((M + j : ℕ) : ℤ)) * U) -
        r ^ j * (F_tail V0 V1 a0 b0 a1 b1 τ r C M - (1 + τ * r ^ (M : ℤ)) * U) ≤
      (1 - r ^ j) * (V0 + C_pos - (M : ℝ) * a0 - U) + τ * r ^ M * ((j : ℝ) * r ^ j) * a1 := by
    unfold F_tail
    have hnegM : max (-(M : ℝ)) 0 = 0 := max_eq_right (by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M])
    have hposM : max (M : ℝ) 0 = (M : ℝ) := max_eq_left (Nat.cast_nonneg M)
    have hnegMj : max (-((M + j : ℕ) : ℝ)) 0 = 0 :=
      max_eq_right (by linarith [show (0 : ℝ) ≤ ((M + j : ℕ) : ℝ) from Nat.cast_nonneg (M + j)])
    have hposMj : max ((M + j : ℕ) : ℝ) 0 = ((M + j : ℕ) : ℝ) :=
      max_eq_left (Nat.cast_nonneg (M + j))
    have hpow : r ^ ((M + j : ℕ) : ℤ) = r ^ j * r ^ (M : ℤ) := by
      rw [zpow_natCast, zpow_natCast, Nat.add_comm M j, pow_add]
    have hpowM : r ^ (M : ℤ) = r ^ M := zpow_natCast r M
    rw [hC_aff j]
    simp only [Int.cast_natCast, Nat.cast_add, hnegM, hposM, hnegMj, hposMj]
    rw [hpow, hpowM]
    have hdrop_a0 : 0 ≤ (j : ℝ) * a0 := mul_nonneg (Nat.cast_nonneg j) ha0
    have hdrop_b1 : 0 ≤ τ * r ^ M * r ^ j * (j : ℝ) * b1 := by positivity
    linarith [show
      (V0 - a0 * ((M : ℝ) + j) - b0 * 0 + τ * (r ^ j * r ^ M) * (V1 + a1 * ((M : ℝ) + j) - b1 * ((M : ℝ) + j)) +
        ((1 - r ^ j) * C_pos + r ^ j * ((1 + τ * r ^ M) * C M)) - (1 + τ * (r ^ j * r ^ M)) * U) -
        r ^ j * (V0 - a0 * M - b0 * 0 + τ * r ^ M * (V1 + a1 * M - b1 * M) + (1 + τ * r ^ M) * C M -
          (1 + τ * r ^ M) * U) =
      (1 - r ^ j) * (V0 + C_pos - (M : ℝ) * a0 - U) + τ * r ^ M * ((j : ℝ) * r ^ j) * a1 -
        (j : ℝ) * a0 - τ * r ^ M * r ^ j * (j : ℝ) * b1 by ring]
  have hX_le : V0 + C_pos - (M : ℝ) * a0 - U ≤ -(τ * a1 * (r ^ (M + 1) / (1 - r))) := by
    linarith
  have hX_nonpos : V0 + C_pos - (M : ℝ) * a0 - U ≤ 0 := by
    have : 0 ≤ τ * a1 * (r ^ (M + 1) / (1 - r)) := by positivity
    linarith
  have hrj_le_r : r ^ j ≤ r := by
    calc r ^ j ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le hj
      _ = r := pow_one r
  have h1r_le : 1 - r ≤ 1 - r ^ j := by linarith
  have hjr_le : (j : ℝ) * r ^ j ≤ r := nat_mul_pow_le_self hr0.le hrhalf j hj
  have h_prod1 : (1 - r ^ j) * (V0 + C_pos - (M : ℝ) * a0 - U) ≤
      (1 - r) * (-(τ * a1 * (r ^ (M + 1) / (1 - r)))) := by
    calc (1 - r ^ j) * (V0 + C_pos - (M : ℝ) * a0 - U)
        ≤ (1 - r) * (V0 + C_pos - (M : ℝ) * a0 - U) :=
          mul_le_mul_of_nonpos_right h1r_le hX_nonpos
      _ ≤ (1 - r) * (-(τ * a1 * (r ^ (M + 1) / (1 - r)))) :=
          mul_le_mul_of_nonneg_left hX_le h1r_pos.le
  have h_eq1 : (1 - r) * (-(τ * a1 * (r ^ (M + 1) / (1 - r)))) = -(τ * r ^ M * r * a1) := by
    rw [pow_succ]
    field_simp [h1r_pos.ne']
    ring
  have h_prod2 : τ * r ^ M * ((j : ℝ) * r ^ j) * a1 ≤ τ * r ^ M * r * a1 := by
    have hcoeff : 0 ≤ τ * r ^ M := by positivity
    calc τ * r ^ M * ((j : ℝ) * r ^ j) * a1
        = (τ * r ^ M * a1) * ((j : ℝ) * r ^ j) := by ring
      _ ≤ (τ * r ^ M * a1) * r := mul_le_mul_of_nonneg_left hjr_le (mul_nonneg hcoeff ha1)
      _ = τ * r ^ M * r * a1 := by ring
  have hG_Mj : F_tail V0 V1 a0 b0 a1 b1 τ r C (M + j : ℕ) - (1 + τ * r ^ ((M + j : ℕ) : ℤ)) * U ≤ 0 := by
    have hrM_le : r ^ j * (F_tail V0 V1 a0 b0 a1 b1 τ r C M - (1 + τ * r ^ (M : ℤ)) * U) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hrj_pos.le hG_M
    linarith
  rw [div_le_iff₀ (hden_pos _)]
  linarith

/-- **Negative infinite-tail affine elimination** (`bounds.md` §3.1, `SPEC.md` §4.3):
For general threshold `U : ℝ`, if `F(-M)/(1 + τ r^{-M}) ≤ U`, `((1 + τ r^t)/(τ r^t)) C(t)` is affine
in `r^{-t}` for `t = -(M + j)` (`j ≥ 0`) with intercept `C_-`, and
`V₁ + C_- - M a₁ + τ⁻¹ a₀ r^{M+1}/(1 - r) ≤ U`, then `F(-(M + j))/(1 + τ r^{-(M+j)}) ≤ U` for all `j : ℕ`. -/
theorem tail_neg_step (V0 V1 a0 b0 a1 b1 τ r C_neg U : ℝ) (C : ℤ → ℝ) (M : ℕ)
    (hr0 : 0 < r) (hrhalf : r < 1 / 2) (hτ : 0 < τ)
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (hM : F_tail V0 V1 a0 b0 a1 b1 τ r C (-(M : ℤ)) / (1 + τ * r ^ (-(M : ℤ))) ≤ U)
    (htail : V1 + C_neg - (M : ℝ) * a1 + τ⁻¹ * a0 * (r ^ (M + 1) / (1 - r)) ≤ U)
    (hC_aff : ∀ j : ℕ, ((1 + τ * r ^ (-((M + j : ℕ) : ℤ))) / (τ * r ^ (-((M + j : ℕ) : ℤ)))) * C (-((M + j : ℕ) : ℤ)) =
      (1 - r ^ j) * C_neg + r ^ j * (((1 + τ * r ^ (-(M : ℤ))) / (τ * r ^ (-(M : ℤ)))) * C (-(M : ℤ)))) :
    ∀ j : ℕ,
      F_tail V0 V1 a0 b0 a1 b1 τ r C (-((M + j : ℕ) : ℤ)) / (1 + τ * r ^ (-((M + j : ℕ) : ℤ))) ≤ U := by
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hM
  have hr1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hrj_pos : 0 < r ^ j := pow_pos hr0 j
  have hτr_pos : ∀ k : ℤ, 0 < τ * r ^ k := fun k => mul_pos hτ (zpow_pos hr0 k)
  have hden_pos : ∀ k : ℤ, 0 < 1 + τ * r ^ k := fun k => by linarith [hτr_pos k]
  let H : ℤ → ℝ := fun t => (τ * r ^ t)⁻¹ * (F_tail V0 V1 a0 b0 a1 b1 τ r C t - (1 + τ * r ^ t) * U)
  have hH_M : H (-(M : ℤ)) ≤ 0 := by
    dsimp [H]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hτr_pos _)).le ?_
    rw [div_le_iff₀ (hden_pos _)] at hM
    linarith
  have h_diff_le : H (-((M + j : ℕ) : ℤ)) - r ^ j * H (-(M : ℤ)) ≤
      (1 - r ^ j) * (V1 + C_neg - (M : ℝ) * a1 - U) + τ⁻¹ * r ^ M * ((j : ℝ) * r ^ j) * a0 := by
    dsimp [H, F_tail]
    have hposM : max (-(-(M : ℤ) : ℝ)) 0 = (M : ℝ) := by
      simp [max_eq_left (Nat.cast_nonneg M)]
    have hnegM : max ((-(M : ℤ) : ℝ)) 0 = 0 := by
      simp [max_eq_right (by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M])]
    have hposMj : max (-(-((M + j : ℕ) : ℤ) : ℝ)) 0 = ((M + j : ℕ) : ℝ) := by
      simp [max_eq_left (Nat.cast_nonneg (M + j))]
    have hnegMj : max ((-((M + j : ℕ) : ℤ) : ℝ)) 0 = 0 := by
      simp [max_eq_right (by linarith [show (0 : ℝ) ≤ (M + j : ℕ) from Nat.cast_nonneg (M + j)])]
    have hH_eval : ∀ k : ℤ, H k =
        (τ * r ^ k)⁻¹ * (V0 - a0 * (k : ℝ) - b0 * max (-(k : ℝ)) 0) +
        (V1 + a1 * (k : ℝ) - b1 * max (k : ℝ) 0) +
        ((1 + τ * r ^ k) / (τ * r ^ k)) * C k - ((τ * r ^ k)⁻¹ * U + U) := by
      intro k
      have hk := (hτr_pos k).ne'
      dsimp [H, F_tail]
      field_simp [hk]
      ring
    have hinvM : (τ * r ^ (-(M : ℤ)))⁻¹ = τ⁻¹ * r ^ M := by
      rw [zpow_neg, zpow_natCast]
      field_simp [hτ.ne', (pow_pos hr0 M).ne']
    have hinvMj : (τ * r ^ (-((M + j : ℕ) : ℤ)))⁻¹ = τ⁻¹ * (r ^ j * r ^ M) := by
      rw [zpow_neg, zpow_natCast, Nat.add_comm M j, pow_add]
      field_simp [hτ.ne', hrj_pos.ne', (pow_pos hr0 M).ne']
    rw [hH_eval (-((M + j : ℕ) : ℤ)), hH_eval (-(M : ℤ)), hC_aff j, hinvM, hinvMj]
    simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_add, hposM, hnegM, hposMj, hnegMj]
    have hdrop_a1 : 0 ≤ (j : ℝ) * a1 := mul_nonneg (Nat.cast_nonneg j) ha1
    have hdrop_b0 : 0 ≤ τ⁻¹ * r ^ M * r ^ j * (j : ℝ) * b0 := by positivity
    linarith [show
      (τ⁻¹ * (r ^ j * r ^ M) * (V0 - a0 * -((M : ℝ) + j) - b0 * ((M : ℝ) + j)) +
        (V1 + a1 * -((M : ℝ) + j) - b1 * 0) +
        ((1 - r ^ j) * C_neg + r ^ j * (((1 + τ * r ^ (-(M : ℤ))) / (τ * r ^ (-(M : ℤ)))) * C (-(M : ℤ)))) -
        (τ⁻¹ * (r ^ j * r ^ M) * U + U)) -
        r ^ j * (τ⁻¹ * r ^ M * (V0 - a0 * -(M : ℝ) - b0 * M) + (V1 + a1 * -(M : ℝ) - b1 * 0) +
          ((1 + τ * r ^ (-(M : ℤ))) / (τ * r ^ (-(M : ℤ)))) * C (-(M : ℤ)) - (τ⁻¹ * r ^ M * U + U)) =
      (1 - r ^ j) * (V1 + C_neg - (M : ℝ) * a1 - U) + τ⁻¹ * r ^ M * ((j : ℝ) * r ^ j) * a0 -
        (j : ℝ) * a1 - τ⁻¹ * r ^ M * r ^ j * (j : ℝ) * b0 by ring]
  have hX_le : V1 + C_neg - (M : ℝ) * a1 - U ≤ -(τ⁻¹ * a0 * (r ^ (M + 1) / (1 - r))) := by
    linarith
  have hX_nonpos : V1 + C_neg - (M : ℝ) * a1 - U ≤ 0 := by
    have : 0 ≤ τ⁻¹ * a0 * (r ^ (M + 1) / (1 - r)) := by positivity
    linarith
  have hrj_le_r : r ^ j ≤ r := by
    calc r ^ j ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le hj
      _ = r := pow_one r
  have h1r_le : 1 - r ≤ 1 - r ^ j := by linarith
  have hjr_le : (j : ℝ) * r ^ j ≤ r := nat_mul_pow_le_self hr0.le hrhalf j hj
  have h_prod1 : (1 - r ^ j) * (V1 + C_neg - (M : ℝ) * a1 - U) ≤
      (1 - r) * (-(τ⁻¹ * a0 * (r ^ (M + 1) / (1 - r)))) := by
    calc (1 - r ^ j) * (V1 + C_neg - (M : ℝ) * a1 - U)
        ≤ (1 - r) * (V1 + C_neg - (M : ℝ) * a1 - U) :=
          mul_le_mul_of_nonpos_right h1r_le hX_nonpos
      _ ≤ (1 - r) * (-(τ⁻¹ * a0 * (r ^ (M + 1) / (1 - r)))) :=
          mul_le_mul_of_nonneg_left hX_le h1r_pos.le
  have h_eq1 : (1 - r) * (-(τ⁻¹ * a0 * (r ^ (M + 1) / (1 - r)))) = -(τ⁻¹ * r ^ M * r * a0) := by
    rw [pow_succ]
    field_simp [h1r_pos.ne']
    ring
  have h_prod2 : τ⁻¹ * r ^ M * ((j : ℝ) * r ^ j) * a0 ≤ τ⁻¹ * r ^ M * r * a0 := by
    have hcoeff : 0 ≤ τ⁻¹ * r ^ M := by positivity
    calc τ⁻¹ * r ^ M * ((j : ℝ) * r ^ j) * a0
        = (τ⁻¹ * r ^ M * a0) * ((j : ℝ) * r ^ j) := by ring
      _ ≤ (τ⁻¹ * r ^ M * a0) * r := mul_le_mul_of_nonneg_left hjr_le (mul_nonneg hcoeff ha0)
      _ = τ⁻¹ * r ^ M * r * a0 := by ring
  have hH_Mj : H (-((M + j : ℕ) : ℤ)) ≤ 0 := by
    have hrM_le : r ^ j * H (-(M : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrj_pos.le hH_M
    linarith
  have hF_le : F_tail V0 V1 a0 b0 a1 b1 τ r C (-((M + j : ℕ) : ℤ)) -
      (1 + τ * r ^ (-((M + j : ℕ) : ℤ))) * U ≤ 0 := by
    have hτr_Mj := hτr_pos (-((M + j : ℕ) : ℤ))
    have heq : F_tail V0 V1 a0 b0 a1 b1 τ r C (-((M + j : ℕ) : ℤ)) -
        (1 + τ * r ^ (-((M + j : ℕ) : ℤ))) * U =
        (τ * r ^ (-((M + j : ℕ) : ℤ))) * H (-((M + j : ℕ) : ℤ)) := by
      dsimp [H]
      field_simp [hτr_Mj.ne']
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos hτr_Mj.le hH_Mj
  rw [div_le_iff₀ (hden_pos _)]
  linarith

end InfiniteTailElimination

end R304S79.Bounds
