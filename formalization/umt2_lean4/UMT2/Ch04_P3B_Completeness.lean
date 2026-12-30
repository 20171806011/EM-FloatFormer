/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch04_P0_Coding
public import UMT2.Ch04_P2_GridAndPermTest
public import UMT2.Ch04_P3A_InfoAndDomination
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field

/-!
# UMT-2 Chapter 4 Part 3B: PermTest Completeness & Gibbs Equilibrium
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section PermTestCompleteness

/-! ### Completeness Helpers: χ² KL Bound, `g` Splitting, and Shift Automorphisms -/

private lemma fin_val_cast_p3b {n m : ℕ} (h : n = m) (i : Fin n) : (Fin.cast h i).1 = i.1 := by
  subst h; rfl

private lemma nat_mul_add_div_self (q r N : ℕ) (hN : 0 < N) (hr : r < N) :
    (q * N + r) / N = q := by
  rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hr, zero_add]

private lemma nat_mul_add_mod_self (q r N : ℕ) (hr : r < N) :
    (q * N + r) % N = r := by
  rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma klDiv_le_chiSq {α : Type*} [Fintype α] {t p : α → ℝ}
    (ht : IsProbDist t) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    klDiv t p ≤ (∑ x : α, (t x - p x) ^ 2 / p x) / Real.log 2 := by
  unfold klDiv log2
  have hlog : ∀ x : α, (if t x = 0 then (0 : ℝ) else t x * Real.log (t x / p x)) ≤
      (t x - p x) ^ 2 / p x + (t x - p x) := by
    intro x
    by_cases htx : t x = 0
    · simp only [htx, ↓reduceIte, zero_sub, neg_sq]
      have hpx := (hp_pos x).ne'
      have hzero : p x ^ 2 / p x + -p x = 0 := by field [hpx]
      linarith
    · simp only [htx, ↓reduceIte]
      have htx_pos : 0 < t x := lt_of_le_of_ne (ht.1 x) (Ne.symm htx)
      have h1 := Real.log_le_sub_one_of_pos (div_pos htx_pos (hp_pos x))
      have h2 : t x * Real.log (t x / p x) ≤ t x * (t x / p x - 1) :=
        mul_le_mul_of_nonneg_left h1 htx_pos.le
      have hid : t x * (t x / p x - 1) = (t x - p x) ^ 2 / p x + (t x - p x) := by
        have hpx := (hp_pos x).ne'
        field [hpx]
      linarith
  have hsum_zero : ∑ x : α, (t x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, ht.2, hp.2, sub_self]
  have hsum_le : ∑ x : α, (if t x = 0 then (0 : ℝ) else t x * Real.log (t x / p x)) ≤
      ∑ x : α, (t x - p x) ^ 2 / p x := by
    calc
      _ ≤ ∑ x : α, ((t x - p x) ^ 2 / p x + (t x - p x)) := Finset.sum_le_sum (fun x _ => hlog x)
      _ = (∑ x : α, (t x - p x) ^ 2 / p x) + ∑ x : α, (t x - p x) := Finset.sum_add_distrib
      _ = ∑ x : α, (t x - p x) ^ 2 / p x := by rw [hsum_zero, add_zero]
  have hrew : (∑ x : α, (if t x = 0 then (0 : ℝ) else t x * (Real.log (t x / p x) / Real.log 2))) =
      (∑ x : α, (if t x = 0 then (0 : ℝ) else t x * Real.log (t x / p x))) / Real.log 2 := by
    rw [finset_sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> [simp; ring]
  rw [hrew]
  exact div_le_div_of_nonneg_right hsum_le log_two_pos.le

private lemma K_J_le_of_hasJCoverSize_ch4 {T : LossTable} {b : ℕ+} {D : ℚ} {hD : 0 ≤ D} {K : ℕ}
    (h : HasJCoverSize T b D K) : K_J T b D hD ≤ K := by
  classical
  by_cases hle : K ≤ T.X ^ b.1
  · exact Nat.find_min' (exists_exact_J_cover T b D hD) ⟨hle, h⟩
  · exact le_trans (K_J_spec T b D hD).1 (le_of_not_ge hle)

private lemma fin_add_sub_cancel {n : ℕ} (a b : Fin n) : a + b - b = a := by
  have : NeZero n := ⟨(Nat.pos_of_ne_zero (Fin.pos a).ne').ne'⟩
  exact add_sub_cancel_right a b

private lemma fin_sub_add_cancel {n : ℕ} (a b : Fin n) : a - b + b = a := by
  have : NeZero n := ⟨(Nat.pos_of_ne_zero (Fin.pos a).ne').ne'⟩
  exact sub_add_cancel a b

private lemma fin_add_sub_cancel_self {n : ℕ} (a b : Fin n) : a + (b - a) = b := by
  have : NeZero n := ⟨(Nat.pos_of_ne_zero (Fin.pos a).ne').ne'⟩
  exact add_sub_cancel a b

private lemma fin_add_sub_cancel_left {n : ℕ} (a b : Fin n) : a + b - a = b := by
  have : NeZero n := ⟨(Nat.pos_of_ne_zero (Fin.pos a).ne').ne'⟩
  exact add_sub_cancel_left a b

private lemma permTest_g_le_P0_aux (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX_eq : L.X = P.M) (hQ_eq : L.Q = P.M0 * P.M0 + P.M0 ^ P.q)
    (hA_eq : L.A = 2 * (P.q * P.N_buf))
    (hc : ∀ x q a, L.c x q a = permTestToLossTable_c T P
      (Fin.cast hX_eq x) (Fin.cast hQ_eq q) (Fin.cast hA_eq a))
    {p : Fin L.X → ℝ} (hp : IsProbDist p) :
    g L p ≤ (P.P0 : ℝ) / (P.denom : ℝ) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have ha_pen_lt : P.q * P.N_buf < L.A := by
    rw [hA_eq]
    have : 0 < P.q * P.N_buf := Nat.mul_pos hq_pos hN_pos
    omega
  let aPen : Fin L.A := ⟨P.q * P.N_buf, ha_pen_lt⟩
  refine Finset.sup'_le (fin_univ_nonempty L.hQ) _ (fun q _ => ?_)
  refine le_trans (Finset.inf'_le (fun a : Fin L.A => ∑ x : Fin L.X, p x * (L.c x q a : ℝ))
    (Finset.mem_univ aPen)) ?_
  have hcost : ∀ x : Fin L.X, (L.c x q aPen : ℝ) = (P.P0 : ℝ) / (P.denom : ℝ) := by
    intro x
    rw [hc x q aPen]
    have ha_cast : (Fin.cast hA_eq aPen).1 = aPen.1 := fin_val_cast_p3b hA_eq aPen
    have hnot : ¬ (Fin.cast hA_eq aPen).1 < P.q * P.N_buf := by
      rw [ha_cast]; dsimp [aPen]; omega
    unfold permTestToLossTable_c
    simp only [hnot, ↓reduceIte, Rat.cast_div]
  simp_rw [hcost, ← Finset.sum_mul, hp.2, one_mul]
  exact le_rfl

private lemma permTest_g_le_P0 (T : PermTest) {D r0 rt : ℚ} (_hD0 : 0 < D) (_hD1 : D < 1)
    (_hr0 : 0 < r0) (_hrt1 : r0 / 2 ≤ rt) (_hrt2 : rt ≤ r0)
    {p : Fin (permTestToLossTable T D r0 rt).X → ℝ} (hp : IsProbDist p) :
    let P := compilerParamsOf T D r0 rt
    g (permTestToLossTable T D r0 rt) p ≤ (P.P0 : ℝ) / (P.denom : ℝ) := by
  intro P
  exact permTest_g_le_P0_aux T P (permTestToLossTable T D r0 rt)
    (permTestToLossTable_X T D r0 rt) (permTestToLossTable_Q T D r0 rt)
    (permTestToLossTable_A T D r0 rt)
    (fun x q a => permTestToLossTable_c_eq T D r0 rt rfl (permTestToLossTable_X T D r0 rt)
      (permTestToLossTable_Q T D r0 rt) (permTestToLossTable_A T D r0 rt) x q a)
    hp

private def permTest_prodFinEquiv (P : CompilerParams) (L : LossTable) (heq_XM : L.X = P.M) :
    Fin P.M0 × Fin P.N_buf ≃ Fin L.X where
  toFun my := Fin.cast heq_XM.symm ⟨my.1.1 * P.N_buf + my.2.1, by
    calc
      my.1.1 * P.N_buf + my.2.1 < my.1.1 * P.N_buf + P.N_buf :=
        Nat.add_lt_add_left my.2.2 _
      _ = (my.1.1 + 1) * P.N_buf := by ring
      _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ my.1.2⟩
  invFun x :=
    let hN_pos := P.N_buf_bounds.1
    (⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
      (lt_of_lt_of_eq x.2 heq_XM) (Nat.mul_comm _ _))⟩,
     ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩)
  left_inv my := by
    have hN_pos := P.N_buf_bounds.1
    ext <;> dsimp only <;> rw [fin_val_cast_p3b]
    · exact nat_mul_add_div_self _ _ _ hN_pos my.2.2
    · exact nat_mul_add_mod_self _ _ _ my.2.2
  right_inv x := by
    ext; dsimp only; rw [fin_val_cast_p3b]
    exact Nat.div_add_mod' x.1 P.N_buf

private lemma permTest_prodFinEquiv_val (P : CompilerParams) (L : LossTable)
    (heq_XM : L.X = P.M) (m : Fin P.M0) (y : Fin P.N_buf) :
    (permTest_prodFinEquiv P L heq_XM (m, y)).1 = m.1 * P.N_buf + y.1 := by
  dsimp only [permTest_prodFinEquiv, Equiv.coe_fn_mk]
  exact fin_val_cast_p3b heq_XM.symm _

private lemma permTestToLossTable_c_split (T : PermTest) (P : CompilerParams)
    (m : Fin P.M0) (y : Fin P.N_buf) (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q))
    (aMain : Fin P.q) (aBuf : Fin P.N_buf)
    (x : Fin P.M) (act : Fin (2 * (P.q * P.N_buf)))
    (hx_div : x.1 / P.N_buf = m.1) (hx_mod : x.1 % P.N_buf = y.1)
    (ha_lt : act.1 < P.q * P.N_buf)
    (ha_div : act.1 / P.N_buf = aMain.1) (ha_mod : act.1 % P.N_buf = aBuf.1) :
    (permTestToLossTable_c T P x qIdx act : ℝ) =
      ((mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ) +
        (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
  have hN_pos := P.N_buf_bounds.1
  have hy_fin : (⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = y := Fin.ext hx_mod
  have ha_fin : (⟨act.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = aBuf := Fin.ext ha_mod
  unfold permTestToLossTable_c
  simp only [ha_lt, ↓reduceIte, hx_div, ha_div, hy_fin, ha_fin]
  rw [Rat.cast_div, Rat.cast_add]

private lemma permTest_g_le_main_add_buf_aux (T : PermTest) (P : CompilerParams) (L : LossTable)
    (heq_XM : L.X = P.M) (heq_Q : L.Q = P.M0 * P.M0 + P.M0 ^ P.q)
    (heq_A : L.A = 2 * (P.q * P.N_buf))
    (hc : ∀ x q a, L.c x q a = permTestToLossTable_c T P
      (Fin.cast heq_XM x) (Fin.cast heq_Q q) (Fin.cast heq_A a))
    (p : Fin L.X → ℝ)
    (p_main : Fin P.M0 → ℝ)
    (hp_main : ∀ m : Fin P.M0, p_main m = ∑ y : Fin P.N_buf, p (Fin.cast heq_XM.symm ⟨
      m.1 * P.N_buf + y.1, by
        calc
          m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
          _ = (m.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩))
    (p_buf : Fin P.N_buf → ℝ)
    (hp_buf : ∀ y : Fin P.N_buf, p_buf y = ∑ m : Fin P.M0, p (Fin.cast heq_XM.symm ⟨
      m.1 * P.N_buf + y.1, by
        calc
          m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
          _ = (m.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩))
    (aBuf : Fin P.N_buf) :
    g L p ≤
      ((Finset.univ.sup' (fin_univ_nonempty (by
          have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
          have hM0 : 0 < P.M0 := by
            unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
          exact Nat.add_pos_left (Nat.mul_pos hM0 hM0) (P.M0 ^ P.q) :
            0 < P.M0 * P.M0 + P.M0 ^ P.q))
          (fun qIdx => mainBayesLoss T P qIdx p_main)) +
        ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  refine Finset.sup'_le (fin_univ_nonempty L.hQ) _ (fun q _ => ?_)
  let qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q) := Fin.cast heq_Q q
  obtain ⟨aMain, _, haMain⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hq_pos)
    (fun aM : Fin P.q => ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ))
  have ha_lt : aMain.1 * P.N_buf + aBuf.1 < P.q * P.N_buf := by
    calc
      aMain.1 * P.N_buf + aBuf.1 < aMain.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left aBuf.2 _
      _ = (aMain.1 + 1) * P.N_buf := by ring
      _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ aMain.2
  have ha_lt_A : aMain.1 * P.N_buf + aBuf.1 < L.A := by rw [heq_A]; omega
  let act : Fin L.A := ⟨aMain.1 * P.N_buf + aBuf.1, ha_lt_A⟩
  refine le_trans (Finset.inf'_le (fun a : Fin L.A => ∑ x : Fin L.X, p x * (L.c x q a : ℝ))
    (Finset.mem_univ act)) ?_
  have hact_div : act.1 / P.N_buf = aMain.1 := nat_mul_add_div_self _ _ _ hN_pos aBuf.2
  have hact_mod : act.1 % P.N_buf = aBuf.1 := nat_mul_add_mod_self _ _ _ aBuf.2
  let e := permTest_prodFinEquiv P L heq_XM
  have hsum_split : ∑ x : Fin L.X, p x * (L.c x q act : ℝ) =
      ((∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ)) +
        ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ m : Fin P.M0, ∀ y : Fin P.N_buf,
        p (e (m, y)) * (L.c (e (m, y)) q act : ℝ) =
        p (e (m, y)) * ((mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ) +
          (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
      intro m y
      have hdiv_c : (Fin.cast heq_XM (e (m, y))).1 / P.N_buf = m.1 := by
        rw [fin_val_cast_p3b, permTest_prodFinEquiv_val]
        exact nat_mul_add_div_self _ _ _ hN_pos y.2
      have hmod_c : (Fin.cast heq_XM (e (m, y))).1 % P.N_buf = y.1 := by
        rw [fin_val_cast_p3b, permTest_prodFinEquiv_val]
        exact nat_mul_add_mod_self _ _ _ y.2
      have ha_c : (Fin.cast heq_A act).1 = act.1 := fin_val_cast_p3b _ _
      have ha_lt_c : (Fin.cast heq_A act).1 < P.q * P.N_buf := by rw [ha_c]; exact ha_lt
      have hact_div_c : (Fin.cast heq_A act).1 / P.N_buf = aMain.1 := by rw [ha_c]; exact hact_div
      have hact_mod_c : (Fin.cast heq_A act).1 % P.N_buf = aBuf.1 := by rw [ha_c]; exact hact_mod
      have hc_eq := permTestToLossTable_c_split T P m y qIdx aMain aBuf
        (Fin.cast heq_XM (e (m, y))) (Fin.cast heq_A act) hdiv_c hmod_c ha_lt_c hact_div_c
        hact_mod_c
      have hq_c : Fin.cast heq_Q q = qIdx := rfl
      rw [hc (e (m, y)) q act, hq_c, hc_eq]
      ring
    simp_rw [hterm, ← finset_sum_div]
    refine congrArg (· / (P.denom : ℝ)) ?_
    have hsplit_my : ∑ m : Fin P.M0, ∑ y : Fin P.N_buf,
        p (e (m, y)) * ((mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ) +
          (bufCostQ P y aBuf : ℝ)) =
        (∑ m : Fin P.M0, ∑ y : Fin P.N_buf,
          p (e (m, y)) * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ)) +
        ∑ m : Fin P.M0, ∑ y : Fin P.N_buf, p (e (m, y)) * (bufCostQ P y aBuf : ℝ) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit_my]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      have hm_sum : ∑ y : Fin P.N_buf, p (e (m, y)) = p_main m := by
        rw [hp_main m]
        refine Finset.sum_congr rfl (fun y _ => congrArg p (Fin.ext ?_))
        rw [permTest_prodFinEquiv_val, fin_val_cast_p3b]
      rw [← Finset.sum_mul, hm_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hy_sum : ∑ m : Fin P.M0, p (e (m, y)) = p_buf y := by
        rw [hp_buf y]
        refine Finset.sum_congr rfl (fun m _ => congrArg p (Fin.ext ?_))
        rw [permTest_prodFinEquiv_val, fin_val_cast_p3b]
      rw [← Finset.sum_mul, hy_sum]
  rw [hsum_split]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hmbl : (∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ)) =
      mainBayesLoss T P qIdx p_main := haMain.symm
  rw [hmbl]
  have hsup := Finset.le_sup' (fun q' : Fin (P.M0 * P.M0 + P.M0 ^ P.q) =>
      mainBayesLoss T P q' p_main) (Finset.mem_univ qIdx)
  linarith

private lemma permTest_g_le_main_add_buf (T : PermTest) {D r0 rt : ℚ} (_hD0 : 0 < D) (_hD1 : D < 1)
    (_hr0 : 0 < r0) (_hrt1 : r0 / 2 ≤ rt) (_hrt2 : rt ≤ r0)
    {p : Fin (permTestToLossTable T D r0 rt).X → ℝ} (_hp : IsProbDist p) :
    let P := compilerParamsOf T D r0 rt
    let p_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
      p ⟨m.1 * P.N_buf + y.1, by
        have h1 : m.1 * P.N_buf + y.1 < P.M := by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2
        exact h1⟩
    let p_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
      p ⟨m.1 * P.N_buf + y.1, by
        have h1 : m.1 * P.N_buf + y.1 < P.M := by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2
        exact h1⟩
    ∀ aBuf : Fin P.N_buf,
      g (permTestToLossTable T D r0 rt) p ≤
        ((Finset.univ.sup' (fin_univ_nonempty (by
            have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
            have hM0 : 0 < P.M0 := by
              unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
            positivity : 0 < P.M0 * P.M0 + P.M0 ^ P.q))
            (fun qIdx => mainBayesLoss T P qIdx p_main)) +
          ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
  intro P p_main p_buf aBuf
  have heq_XM := permTestToLossTable_X T D r0 rt
  have heq_Q := permTestToLossTable_Q T D r0 rt
  have heq_A := permTestToLossTable_A T D r0 rt
  exact permTest_g_le_main_add_buf_aux T P (permTestToLossTable T D r0 rt)
    heq_XM heq_Q heq_A
    (fun x q a => permTestToLossTable_c_eq T D r0 rt rfl heq_XM heq_Q heq_A x q a)
    p p_main (fun m => Finset.sum_congr rfl (fun y _ =>
      congrArg p (Fin.ext (fin_val_cast_p3b _ _).symm)))
    p_buf (fun y => Finset.sum_congr rfl (fun m _ =>
      congrArg p (Fin.ext (fin_val_cast_p3b _ _).symm)))
    aBuf

lemma mainIdxEncode_eta (P : CompilerParams) (m : Fin P.M0) :
    mainIdxEncode P (mainRaw P m.1) (mainSig P m.1) (mainTag P m.1) = m := by
  unfold mainIdxEncode mainRaw mainSig mainTag
  set hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  set L : ℕ := 4 + P.lSig
  have hu : (fun i : Fin L => if h : i.1 < 4 then
      natToTuple hq L (m.1 % P.q ^ L) ⟨i.1, by omega⟩
      else natToTuple hq L (m.1 % P.q ^ L) ⟨4 + (i.1 - 4), by omega⟩) =
      natToTuple hq L (m.1 % P.q ^ L) := by
    ext i
    by_cases hi : i.1 < 4
    · simp [hi]
    · have heq : (⟨4 + (i.1 - 4), by have := i.2; omega⟩ : Fin L) = i := by
        ext; dsimp only; omega
      simp [hi, heq]
  have hdiv_lt : m.1 / P.q ^ L < P.T_tag := by
    have hm := m.2
    unfold CompilerParams.M0 at hm
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hm)
  ext
  dsimp only
  rw [hu, tupleToNat_natToTuple hq L (m.1 % P.q ^ L) (Nat.mod_lt _ (pow_pos hq L)),
    Nat.mod_eq_of_lt hdiv_lt, Nat.div_add_mod']

private lemma findAffineDatum_shift_any_imp (q j d3 dm : ℕ) (hq : 0 < q) (obsA obsB : ℕ → ℕ)
    (hA_lt : ∀ t : Fin q, obsA t.1 < q)
    (hrel : ∀ t : Fin q, obsB ((t.1 + d3) % q) = (obsA t.1 + dm) % q)
    (hex : ∃ γB < q, q - 1 ≤
      ((List.range q).filter (fun t => decide (affineMarker q j γB t = obsB t))).length) :
    ∃ γA < q, q - 1 ≤
      ((List.range q).filter (fun t => decide (affineMarker q j γA t = obsA t))).length := by
  obtain ⟨γB, _, hcnt⟩ := hex
  let γA := (γB + (2 * j + 1) * d3 + (q - dm % q)) % q
  refine ⟨γA, Nat.mod_lt _ hq, ?_⟩
  rw [list_range_filter_len_eq_fin_card] at hcnt ⊢
  let f : Fin q → Fin q := fun t => ⟨(t.1 + d3) % q, Nat.mod_lt _ hq⟩
  let g : Fin q → Fin q := fun t' => ⟨(t'.1 + (q - d3 % q)) % q, Nat.mod_lt _ hq⟩
  have hfg : ∀ t' : Fin q, f (g t') = t' := by
    intro t'; ext; dsimp [f, g]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hd_lt : d3 % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod d3 q
    have h1 : t'.1 + (q - d3 % q) + d3 = t'.1 + (d3 / q + 1) * q := by
      rw [Nat.add_mul, one_mul, mul_comm (d3 / q) q]; omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t'.2]
  have hgf : ∀ t : Fin q, g (f t) = t := by
    intro t; ext; dsimp [f, g]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hd_lt : d3 % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod d3 q
    have h1 : t.1 + d3 + (q - d3 % q) = t.1 + (d3 / q + 1) * q := by
      rw [Nat.add_mul, one_mul, mul_comm (d3 / q) q]; omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
  have hcard_eq : (Finset.univ.filter (fun t' : Fin q =>
      decide (affineMarker q j γB t'.1 = obsB t'.1) = true)).card =
      (Finset.univ.filter (fun t : Fin q =>
      decide (affineMarker q j γB (f t).1 = obsB (f t).1) = true)).card := by
    symm
    refine Finset.card_nbij' f g ?_ ?_ (fun t _ => hgf t) (fun t' _ => hfg t')
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro t' ht'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
      rwa [hfg t']
  rw [hcard_eq] at hcnt
  refine le_trans hcnt (Finset.card_le_card (fun t ht => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht ⊢
  have hm_eq : affineMarker q j γB (f t).1 = (obsA t.1 + dm) % q := ht.trans (hrel t)
  have haff : affineMarker q j γB (f t).1 = (affineMarker q j γA t.1 + dm) % q := by
    unfold affineMarker γA; dsimp [f]
    have hdm_lt : dm % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod dm q
    have hsum1 : ((2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) + dm) =
        ((2 * j + 1) * (t.1 + d3) + γB) + (dm / q + 1) * q := by
      have h1 : (q - dm % q) + dm = (dm / q + 1) * q := by
        rw [Nat.add_mul, one_mul, mul_comm (dm / q) q]; omega
      calc
        (2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) + dm
            = (2 * j + 1) * t.1 + (2 * j + 1) * d3 + γB + ((q - dm % q) + dm) := by ring
        _ = (2 * j + 1) * (t.1 + d3) + γB + (dm / q + 1) * q := by rw [h1]; ring
    calc
      ((2 * j + 1) * ((t.1 + d3) % q) + γB) % q
          = ((2 * j + 1) * (t.1 + d3) + γB) % q := by
            rw [Nat.add_mod, Nat.mul_mod (2 * j + 1), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (((2 * j + 1) * (t.1 + d3) + γB) + (dm / q + 1) * q) % q :=
            (Nat.add_mul_mod_self_right _ _ _).symm
      _ = ((2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) + dm) % q := by
            rw [hsum1]
      _ = ((2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) % q + dm) % q := by
            conv_rhs =>
              rw [Nat.add_mod _ dm, Nat.add_mod ((2 * j + 1) * t.1), Nat.mod_mod,
                ← Nat.add_mod ((2 * j + 1) * t.1), ← Nat.add_mod _ dm]
      _ = (((2 * j + 1) * t.1 + γA) % q + dm) % q := by
            conv_rhs => rw [Nat.add_mod _ dm, Nat.mod_mod, ← Nat.add_mod _ dm]
  have hmod_cancel : (affineMarker q j γA t.1 + dm) % q = (obsA t.1 + dm) % q := by
    rw [← haff, hm_eq]
  have hlt1 : affineMarker q j γA t.1 < q := Nat.mod_lt _ hq
  have hlt2 : obsA t.1 < q := hA_lt t
  have hdm_lt : dm % q < q := Nat.mod_lt _ hq
  have hmod := Nat.div_add_mod dm q
  have hcancel : ∀ x : ℕ, x < q → (x + dm + (q - dm % q)) % q = x := fun x hx => by
    have h1 : x + dm + (q - dm % q) = x + (dm / q + 1) * q := by
      rw [Nat.add_mul, one_mul, mul_comm (dm / q) q]; omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  calc
    affineMarker q j γA t.1
        = ((affineMarker q j γA t.1 + dm) + (q - dm % q)) % q := (hcancel _ hlt1).symm
    _ = ((affineMarker q j γA t.1 + dm) % q + (q - dm % q)) % q := by
          conv_rhs => rw [Nat.add_mod _ (q - dm % q), Nat.mod_mod, ← Nat.add_mod _ (q - dm % q)]
    _ = ((obsA t.1 + dm) % q + (q - dm % q)) % q := by rw [hmod_cancel]
    _ = ((obsA t.1 + dm) + (q - dm % q)) % q := by
          rw [Nat.add_mod _ (q - dm % q), Nat.mod_mod, ← Nat.add_mod _ (q - dm % q)]
    _ = obsA t.1 := hcancel _ hlt2

private lemma findAffineDatum_shift_eq (q mWords : ℕ) (hq : 0 < q) (d3 dm : ℕ)
    (obs1 obs2 : ℕ → ℕ)
    (h1_lt : ∀ t : Fin q, obs1 t.1 < q) (h2_lt : ∀ t : Fin q, obs2 t.1 < q)
    (hrel : ∀ t : Fin q, obs2 ((t.1 + d3) % q) = (obs1 t.1 + dm) % q) :
    findAffineDatum q mWords obs2 = findAffineDatum q mWords obs1 := by
  unfold findAffineDatum
  congr 1; funext j
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · exact findAffineDatum_shift_any_imp q j d3 dm hq obs1 obs2 h1_lt hrel
  · refine findAffineDatum_shift_any_imp q j (q - d3 % q) (q - dm % q) hq obs2 obs1 h2_lt ?_
    intro t'
    let t : Fin q := ⟨(t'.1 + (q - d3 % q)) % q, Nat.mod_lt _ hq⟩
    have htf : (t.1 + d3) % q = t'.1 := by
      dsimp [t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hd_lt : d3 % q < q := Nat.mod_lt _ hq
      have hmod := Nat.div_add_mod d3 q
      have h1 : t'.1 + (q - d3 % q) + d3 = t'.1 + (d3 / q + 1) * q := by
        rw [Nat.add_mul, one_mul, mul_comm (d3 / q) q]; omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t'.2]
    have h1 := hrel t
    rw [htf] at h1
    have hdm_lt : dm % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod dm q
    calc
      obs1 t.1 = (obs1 t.1 + (dm / q + 1) * q) % q := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h1_lt t)]
      _ = (obs1 t.1 + dm + (q - dm % q)) % q := by
            congr 1; rw [Nat.add_mul, one_mul, mul_comm (dm / q) q]; omega
      _ = ((obs1 t.1 + dm) % q + (q - dm % q)) % q :=
            (Nat.mod_add_mod (obs1 t.1 + dm) q (q - dm % q)).symm
      _ = (obs2 t'.1 + (q - dm % q)) % q := by rw [← h1]

/-- Permutation on `Fin P.M0` shifting `(raw, sig, tag)` by `(dRaw, dSig, dTag)`. -/
def shiftPermM (P : CompilerParams) (dRaw : Fin 4 → Fin P.q)
    (dSig : Fin P.lSig → Fin P.q) (dTag : Fin P.T_tag) : Equiv.Perm (Fin P.M0) where
  toFun m := mainIdxEncode P (fun r => mainRaw P m.1 r + dRaw r)
    (fun ℓ => mainSig P m.1 ℓ + dSig ℓ) (mainTag P m.1 + dTag)
  invFun m := mainIdxEncode P (fun r => mainRaw P m.1 r - dRaw r)
    (fun ℓ => mainSig P m.1 ℓ - dSig ℓ) (mainTag P m.1 - dTag)
  left_inv m := by
    simp only [mainRaw_mainIdxEncode, mainSig_mainIdxEncode, mainTag_mainIdxEncode,
      fin_add_sub_cancel]
    exact mainIdxEncode_eta P m
  right_inv m := by
    simp only [mainRaw_mainIdxEncode, mainSig_mainIdxEncode, mainTag_mainIdxEncode,
      fin_sub_add_cancel]
    exact mainIdxEncode_eta P m

private lemma shiftPermM_apply (P : CompilerParams) (dRaw : Fin 4 → Fin P.q)
    (dSig : Fin P.lSig → Fin P.q) (dTag : Fin P.T_tag) (m : Fin P.M0) :
    shiftPermM P dRaw dSig dTag m =
      mainIdxEncode P (fun r => mainRaw P m.1 r + dRaw r)
        (fun ℓ => mainSig P m.1 ℓ + dSig ℓ) (mainTag P m.1 + dTag) := rfl

private lemma shiftPermM_fields (P : CompilerParams) (dRaw : Fin 4 → Fin P.q)
    (dSig : Fin P.lSig → Fin P.q) (dTag : Fin P.T_tag) (m : Fin P.M0) :
    (∀ r, mainRaw P (shiftPermM P dRaw dSig dTag m).1 r = mainRaw P m.1 r + dRaw r) ∧
    (∀ ℓ, mainSig P (shiftPermM P dRaw dSig dTag m).1 ℓ = mainSig P m.1 ℓ + dSig ℓ) ∧
    mainTag P (shiftPermM P dRaw dSig dTag m).1 = mainTag P m.1 + dTag := by
  refine ⟨fun r => ?_, fun ℓ => ?_, ?_⟩
  · rw [shiftPermM_apply]
    exact mainRaw_mainIdxEncode P (fun r => mainRaw P m.1 r + dRaw r)
      (fun ℓ => mainSig P m.1 ℓ + dSig ℓ) (mainTag P m.1 + dTag) r
  · rw [shiftPermM_apply]
    exact mainSig_mainIdxEncode P (fun r => mainRaw P m.1 r + dRaw r)
      (fun ℓ => mainSig P m.1 ℓ + dSig ℓ) (mainTag P m.1 + dTag) ℓ
  · rw [shiftPermM_apply]
    exact mainTag_mainIdxEncode P (fun r => mainRaw P m.1 r + dRaw r)
      (fun ℓ => mainSig P m.1 ℓ + dSig ℓ) (mainTag P m.1 + dTag)

/-- Permutation on `Fin P.M` shifting `(raw, sig, tag, buf)` by decoded shift `s : Fin P.M`. -/
def shiftPermX (P : CompilerParams) (s : Fin P.M) : Equiv.Perm (Fin P.M) :=
  let hN := P.N_buf_bounds.1
  let ms := s.1 / P.N_buf
  let bs : Fin P.N_buf := ⟨s.1 % P.N_buf, Nat.mod_lt _ hN⟩
  let σM := shiftPermM P (mainRaw P ms) (mainSig P ms) (mainTag P ms)
  { toFun := fun x =>
      let m : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩
      let b : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN⟩
      ⟨(σM m).1 * P.N_buf + (b + bs).1, by
        unfold CompilerParams.M
        calc
          (σM m).1 * P.N_buf + (b + bs).1 < (σM m).1 * P.N_buf + P.N_buf :=
            Nat.add_lt_add_left (b + bs).2 _
          _ = ((σM m).1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ (σM m).2⟩
    invFun := fun x =>
      let m : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩
      let b : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN⟩
      ⟨(σM.symm m).1 * P.N_buf + (b - bs).1, by
        unfold CompilerParams.M
        calc
          (σM.symm m).1 * P.N_buf + (b - bs).1 < (σM.symm m).1 * P.N_buf + P.N_buf :=
            Nat.add_lt_add_left (b - bs).2 _
          _ = ((σM.symm m).1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ (σM.symm m).2⟩
    left_inv := fun x => by
      dsimp
      have hdiv : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) / P.N_buf = a.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt c.2, zero_add]
      have hmod : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) % P.N_buf = c.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
      ext
      simp only [hdiv, hmod, Fin.eta, Equiv.symm_apply_apply, fin_add_sub_cancel]
      exact Nat.div_add_mod' x.1 P.N_buf
    right_inv := fun x => by
      dsimp
      have hdiv : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) / P.N_buf = a.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt c.2, zero_add]
      have hmod : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) % P.N_buf = c.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
      ext
      simp only [hdiv, hmod, Fin.eta, Equiv.apply_symm_apply, fin_sub_add_cancel]
      exact Nat.div_add_mod' x.1 P.N_buf }

private lemma shiftPermX_val (P : CompilerParams) (s x : Fin P.M) :
    (shiftPermX P s x).1 =
      (shiftPermM P (mainRaw P (s.1 / P.N_buf)) (mainSig P (s.1 / P.N_buf))
        (mainTag P (s.1 / P.N_buf))
        ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩).1 * P.N_buf +
      ((⟨x.1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩ : Fin P.N_buf) +
       ⟨s.1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩).1 := rfl

private lemma shiftPermX_transitive_unique (P : CompilerParams) (x0 y : Fin P.M) :
    ∃! s : Fin P.M, shiftPermX P s x0 = y := by
  have hN := P.N_buf_bounds.1
  have : NeZero P.q := ⟨(lt_of_lt_of_le (by norm_num) P.q_ge_32).ne'⟩
  have : NeZero P.T_tag := ⟨P.T_tag_pos.ne'⟩
  have : NeZero P.N_buf := ⟨hN.ne'⟩
  let m0 : Fin P.M0 := ⟨x0.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x0.2)⟩
  let b0 : Fin P.N_buf := ⟨x0.1 % P.N_buf, Nat.mod_lt _ hN⟩
  let m1 : Fin P.M0 := ⟨y.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact y.2)⟩
  let b1 : Fin P.N_buf := ⟨y.1 % P.N_buf, Nat.mod_lt _ hN⟩
  let ms := mainIdxEncode P (fun r => mainRaw P m1.1 r - mainRaw P m0.1 r)
    (fun ℓ => mainSig P m1.1 ℓ - mainSig P m0.1 ℓ) (mainTag P m1.1 - mainTag P m0.1)
  let bs := b1 - b0
  let s : Fin P.M := ⟨ms.1 * P.N_buf + bs.1, by
    unfold CompilerParams.M
    calc
      ms.1 * P.N_buf + bs.1 < ms.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left bs.2 _
      _ = (ms.1 + 1) * P.N_buf := by ring
      _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ ms.2⟩
  refine ⟨s, ?_, ?_⟩
  · ext
    have hs_div : s.1 / P.N_buf = ms.1 := by
      dsimp [s]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN,
        Nat.div_eq_of_lt bs.2, zero_add]
    have hs_mod : s.1 % P.N_buf = bs.1 := by
      dsimp [s]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bs.2]
    rw [shiftPermX_val]
    have hbx : (⟨s.1 % P.N_buf, Nat.mod_lt _ hN⟩ : Fin P.N_buf) = bs := Fin.ext hs_mod
    have hx0_m : (⟨x0.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x0.2)⟩ :
        Fin P.M0) = m0 := rfl
    have hx0_b : (⟨x0.1 % P.N_buf, Nat.mod_lt _ hN⟩ : Fin P.N_buf) = b0 := rfl
    rw [hs_div, hbx, hx0_m, hx0_b]
    have hσM : shiftPermM P (mainRaw P ms.1) (mainSig P ms.1) (mainTag P ms.1) m0 = m1 := by
      rw [shiftPermM_apply]
      dsimp only [ms]
      simp only [mainRaw_mainIdxEncode, mainSig_mainIdxEncode, mainTag_mainIdxEncode,
        fin_add_sub_cancel_self]
      exact mainIdxEncode_eta P m1
    rw [hσM]
    have hadd : b0 + bs = b1 := fin_add_sub_cancel_self b0 b1
    rw [hadd]
    exact Nat.div_add_mod' y.1 P.N_buf
  · intro s' hs'
    have hs'_div : s'.1 / P.N_buf < P.M0 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact s'.2)
    have hx_eq : (shiftPermX P s' x0).1 = y.1 := congrArg Fin.val hs'
    have hdiv_y : ((shiftPermX P s' x0).1) / P.N_buf = y.1 / P.N_buf := congrArg (· / P.N_buf) hx_eq
    have hmod_y : ((shiftPermX P s' x0).1) % P.N_buf = y.1 % P.N_buf := congrArg (· % P.N_buf) hx_eq
    rw [shiftPermX_val] at hdiv_y hmod_y
    rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (Fin.isLt _),
      zero_add] at hdiv_y
    rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at hmod_y
    have hσ_eq : shiftPermM P (mainRaw P (s'.1 / P.N_buf)) (mainSig P (s'.1 / P.N_buf))
        (mainTag P (s'.1 / P.N_buf)) m0 = m1 := Fin.ext hdiv_y
    have hfields := shiftPermM_fields P (mainRaw P (s'.1 / P.N_buf))
      (mainSig P (s'.1 / P.N_buf)) (mainTag P (s'.1 / P.N_buf)) m0
    have hr_s : ∀ r, mainRaw P (s'.1 / P.N_buf) r = mainRaw P m1.1 r - mainRaw P m0.1 r := by
      intro r
      have h1 := hfields.1 r
      rw [hσ_eq] at h1
      exact eq_sub_of_add_eq' h1.symm
    have hsg_s : ∀ ℓ, mainSig P (s'.1 / P.N_buf) ℓ = mainSig P m1.1 ℓ - mainSig P m0.1 ℓ := by
      intro ℓ
      have h1 := hfields.2.1 ℓ
      rw [hσ_eq] at h1
      exact eq_sub_of_add_eq' h1.symm
    have htg_s : mainTag P (s'.1 / P.N_buf) = mainTag P m1.1 - mainTag P m0.1 := by
      have h1 := hfields.2.2
      rw [hσ_eq] at h1
      exact eq_sub_of_add_eq' h1.symm
    have hm_s' : (⟨s'.1 / P.N_buf, hs'_div⟩ : Fin P.M0) = ms := by
      rw [← mainIdxEncode_eta P ⟨s'.1 / P.N_buf, hs'_div⟩]
      dsimp only [ms]
      rw [funext hr_s, funext hsg_s, htg_s]
    have hb_s' : (⟨s'.1 % P.N_buf, Nat.mod_lt _ hN⟩ : Fin P.N_buf) = bs := by
      have hb_eq : b0 + ⟨s'.1 % P.N_buf, Nat.mod_lt _ hN⟩ = b1 := Fin.ext hmod_y
      dsimp [bs]
      exact eq_sub_of_add_eq' hb_eq
    ext
    dsimp only [s]
    rw [← congrArg Fin.val hm_s', ← congrArg Fin.val hb_s']
    exact (Nat.div_add_mod' s'.1 P.N_buf).symm

private lemma empiricalCounts_perm_image {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q)
    (x : Fin q) :
    empiricalCounts q (fun r => σ (vals r)) (σ x) = empiricalCounts q vals x := by
  unfold empiricalCounts
  congr 1; ext r; simp [σ.apply_eq_iff_eq]

private lemma dU_empQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    dU_empQ q (fun r => σ (vals r)) = dU_empQ q vals := by
  unfold dU_empQ
  dsimp only
  refine congrArg (fun n : ℕ => (n : ℚ) / (2 * (q : ℚ))) ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [empiricalCounts_perm_image]

private lemma V_empQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    V_empQ q (fun r => σ (vals r)) = V_empQ q vals := by
  unfold V_empQ
  have hsup : Finset.univ.sup (empiricalCounts q (fun r => σ (vals r))) =
      Finset.univ.sup (empiricalCounts q vals) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le (fun y _ => ?_)
      rw [← σ.apply_symm_apply y, empiricalCounts_perm_image]
      exact Finset.le_sup (Finset.mem_univ (σ.symm y))
    · refine Finset.sup_le (fun x _ => ?_)
      rw [← empiricalCounts_perm_image σ vals x]
      exact Finset.le_sup (Finset.mem_univ (σ x))
  rw [hsup, dU_empQ_perm]

private lemma F_empQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    F_empQ q (fun r => σ (vals r)) = F_empQ q vals := by
  unfold F_empQ; rw [dU_empQ_perm]

private lemma isNearPrototypeQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    isNearPrototypeQ q (fun r => σ (vals r)) = isNearPrototypeQ q vals := by
  unfold isNearPrototypeQ
  have hsup : Finset.univ.sup (empiricalCounts q (fun r => σ (vals r))) =
      Finset.univ.sup (empiricalCounts q vals) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le (fun y _ => ?_)
      rw [← σ.apply_symm_apply y, empiricalCounts_perm_image]
      exact Finset.le_sup (Finset.mem_univ (σ.symm y))
    · refine Finset.sup_le (fun x _ => ?_)
      rw [← empiricalCounts_perm_image σ vals x]
      exact Finset.le_sup (Finset.mem_univ (σ x))
  rw [hsup, dU_empQ_perm]

private lemma isPureTuple_perm {q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Fin q))
    (vals : Fin q → Fin q) :
    isPureTuple q hq (fun r => σ (vals r)) = isPureTuple q hq vals := by
  unfold isPureTuple; simp [σ.apply_eq_iff_eq]

private lemma isLatinTuple_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    isLatinTuple q (fun r => σ (vals r)) = isLatinTuple q vals := by
  unfold isLatinTuple
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro h x; obtain ⟨r, hr⟩ := h (σ x); exact ⟨r, σ.injective hr⟩
  · intro h y; obtain ⟨r, hr⟩ := h (σ.symm y); exact ⟨r, by rw [hr, σ.apply_symm_apply]⟩

private def permCast {n m : ℕ} (h : n = m) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun x := Fin.cast h.symm (σ (Fin.cast h x))
  invFun x := Fin.cast h.symm (σ.symm (Fin.cast h x))
  left_inv x := by subst h; simp
  right_inv x := by subst h; simp

private lemma permCast_cast {n m : ℕ} (h : n = m) (σ : Equiv.Perm (Fin m)) (x : Fin n) :
    Fin.cast h (permCast h σ x) = σ (Fin.cast h x) := by
  subst h; rfl

private def permQFun (P : CompilerParams) (π : Equiv.Perm (Fin P.M0))
    (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) : Fin (P.M0 * P.M0 + P.M0 ^ P.q) :=
  let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  if hq : q.1 < P.M0 * P.M0 then
    let m1 : Fin P.M0 := ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩
    let m2 : Fin P.M0 := ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩
    ⟨(π m1).1 * P.M0 + (π m2).1, by
      have hlt : (π m1).1 * P.M0 + (π m2).1 < P.M0 * P.M0 := by
        calc
          (π m1).1 * P.M0 + (π m2).1 < (π m1).1 * P.M0 + P.M0 :=
            Nat.add_lt_add_left (π m2).2 _
          _ = ((π m1).1 + 1) * P.M0 := by ring
          _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ (π m1).2
      omega⟩
  else
    let pIdx := q.1 - P.M0 * P.M0
    let xs := natToTuple hM0_pos P.q pIdx
    let tup := tupleToNat P.M0 P.q (fun r => π (xs r))
    ⟨P.M0 * P.M0 + tup, by
      have htup := tupleToNat_lt hM0_pos P.q (fun r => π (xs r))
      omega⟩

private lemma permQFun_comp (P : CompilerParams) (π₁ π₂ : Equiv.Perm (Fin P.M0))
    (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) :
    permQFun P π₁ (permQFun P π₂ q) = permQFun P (π₁ * π₂) q := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  by_cases hq : q.1 < P.M0 * P.M0
  · let m1 : Fin P.M0 := ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩
    let m2 : Fin P.M0 := ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩
    have hlt2 : (π₂ m1).1 * P.M0 + (π₂ m2).1 < P.M0 * P.M0 := by
      calc
        (π₂ m1).1 * P.M0 + (π₂ m2).1 < (π₂ m1).1 * P.M0 + P.M0 :=
          Nat.add_lt_add_left (π₂ m2).2 _
        _ = ((π₂ m1).1 + 1) * P.M0 := by ring
        _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ (π₂ m1).2
    have h2 : permQFun P π₂ q = ⟨(π₂ m1).1 * P.M0 + (π₂ m2).1, Nat.lt_of_lt_of_le hlt2
        (Nat.le_add_right _ _)⟩ := by
      unfold permQFun; simp only [hq, ↓reduceDIte]; rfl
    rw [h2]
    unfold permQFun
    simp only [hq, ↓reduceDIte, hlt2]
    ext; dsimp only
    have hdiv : ((π₂ m1).1 * P.M0 + (π₂ m2).1) / P.M0 = (π₂ m1).1 := by
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hM0_pos,
        Nat.div_eq_of_lt (π₂ m2).2, zero_add]
    have hmod : ((π₂ m1).1 * P.M0 + (π₂ m2).1) % P.M0 = (π₂ m2).1 := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (π₂ m2).2]
    have hp1 : (π₁ ⟨((π₂ m1).1 * P.M0 + (π₂ m2).1) / P.M0, Nat.div_lt_of_lt_mul hlt2⟩).1 =
        ((π₁ * π₂) m1).1 := congrArg (fun z => (π₁ z).1) (Fin.ext hdiv)
    have hp2 : (π₁ ⟨((π₂ m1).1 * P.M0 + (π₂ m2).1) % P.M0, Nat.mod_lt _ hM0_pos⟩).1 =
        ((π₁ * π₂) m2).1 := congrArg (fun z => (π₁ z).1) (Fin.ext hmod)
    rw [hp1, hp2]
  · let tup₂ := tupleToNat P.M0 P.q (fun r => π₂ (natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0) r))
    have htup2 : tup₂ < P.M0 ^ P.q := tupleToNat_lt hM0_pos P.q _
    have hge2 : ¬ (P.M0 * P.M0 + tup₂ < P.M0 * P.M0) := by omega
    have h2 : permQFun P π₂ q = ⟨P.M0 * P.M0 + tup₂, by omega⟩ := by
      unfold permQFun; simp only [hq, ↓reduceDIte]; rfl
    rw [h2]
    unfold permQFun
    simp only [hq, ↓reduceDIte, hge2]
    ext; dsimp only
    have hsub : P.M0 * P.M0 + tup₂ - P.M0 * P.M0 = tup₂ := Nat.add_sub_cancel_left _ _
    rw [hsub, natToTuple_tupleToNat hM0_pos P.q]
    rfl

private lemma permQFun_lt_val (P : CompilerParams) (π : Equiv.Perm (Fin P.M0))
    (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (hq : q.1 < P.M0 * P.M0) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let hM0_pos : 0 < P.M0 := by
      unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
    (permQFun P π q).1 =
      (π ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 +
        (π ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1 := by
  unfold permQFun; simp only [hq, ↓reduceDIte]

private lemma permQFun_ge_val (P : CompilerParams) (π : Equiv.Perm (Fin P.M0))
    (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (hq : ¬ q.1 < P.M0 * P.M0) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let hM0_pos : 0 < P.M0 := by
      unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
    (permQFun P π q).1 =
      P.M0 * P.M0 +
        tupleToNat P.M0 P.q (fun r => π (natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0) r)) := by
  unfold permQFun; simp only [hq, ↓reduceDIte]

private lemma permQFun_one (P : CompilerParams)
    (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) : permQFun P 1 q = q := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  unfold permQFun
  by_cases hq : q.1 < P.M0 * P.M0
  · simp only [hq, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]
    ext; exact Nat.div_add_mod' q.1 P.M0
  · simp only [hq, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]
    have hlt_q : q.1 - P.M0 * P.M0 < P.M0 ^ P.q := by have := q.2; omega
    ext; dsimp only
    rw [tupleToNat_natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0) hlt_q]
    omega

private def permQShift (P : CompilerParams) (π : Equiv.Perm (Fin P.M0)) :
    Equiv.Perm (Fin (P.M0 * P.M0 + P.M0 ^ P.q)) where
  toFun := permQFun P π
  invFun := permQFun P π⁻¹
  left_inv q := by rw [permQFun_comp, inv_mul_cancel, permQFun_one]
  right_inv q := by rw [permQFun_comp, mul_inv_cancel, permQFun_one]

private lemma permQShift_lt_val (P : CompilerParams) (π : Equiv.Perm (Fin P.M0))
    (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (hq : q.1 < P.M0 * P.M0) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let hM0_pos : 0 < P.M0 := by
      unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
    (permQShift P π q).1 =
      (π ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 +
        (π ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1 :=
  permQFun_lt_val P π q hq

private lemma permQShift_ge_val (P : CompilerParams) (π : Equiv.Perm (Fin P.M0))
    (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (hq : ¬ q.1 < P.M0 * P.M0) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let hM0_pos : 0 < P.M0 := by
      unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
    (permQShift P π q).1 =
      P.M0 * P.M0 +
        tupleToNat P.M0 P.q (fun r => π (natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0) r)) :=
  permQFun_ge_val P π q hq

private def permAFun (P : CompilerParams) (bs : Fin P.N_buf)
    (a : Fin (2 * (P.q * P.N_buf))) : Fin (2 * (P.q * P.N_buf)) :=
  let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  if ha : a.1 < P.q * P.N_buf then
    let aM := a.1 / P.N_buf
    let aB : Fin P.N_buf := ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
    ⟨aM * P.N_buf + (aB + bs).1, by
      have haM : aM < P.q := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ha (Nat.mul_comm _ _))
      calc
        aM * P.N_buf + (aB + bs).1 < aM * P.N_buf + P.N_buf :=
          Nat.add_lt_add_left (aB + bs).2 _
        _ = (aM + 1) * P.N_buf := by ring
        _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
        _ < 2 * (P.q * P.N_buf) := by
          have hpos : 0 < P.q * P.N_buf := Nat.mul_pos hq_pos hN_pos
          omega⟩
  else a

private lemma permAFun_lt_val (P : CompilerParams) (bs : Fin P.N_buf)
    (a : Fin (2 * (P.q * P.N_buf))) (ha : a.1 < P.q * P.N_buf) :
    (permAFun P bs a).1 =
      (a.1 / P.N_buf) * P.N_buf +
        ((⟨a.1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩ : Fin P.N_buf) + bs).1 := by
  unfold permAFun; simp only [ha, ↓reduceDIte]

private lemma permAFun_ge_val (P : CompilerParams) (bs : Fin P.N_buf)
    (a : Fin (2 * (P.q * P.N_buf))) (ha : ¬ a.1 < P.q * P.N_buf) :
    (permAFun P bs a).1 = a.1 := by
  unfold permAFun; simp only [ha, ↓reduceDIte]

private lemma permAFun_comp (P : CompilerParams) (bs1 bs2 : Fin P.N_buf)
    (a : Fin (2 * (P.q * P.N_buf))) :
    permAFun P bs1 (permAFun P bs2 a) = permAFun P (bs2 + bs1) a := by
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  by_cases ha : a.1 < P.q * P.N_buf
  · have haM : a.1 / P.N_buf < P.q :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ha (Nat.mul_comm _ _))
    let aB : Fin P.N_buf := ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
    have hlt2 : (permAFun P bs2 a).1 < P.q * P.N_buf := by
      rw [permAFun_lt_val P bs2 a ha]
      calc
        _ < (a.1 / P.N_buf) * P.N_buf + P.N_buf := Nat.add_lt_add_left (Fin.isLt _) _
        _ = (a.1 / P.N_buf + 1) * P.N_buf := by ring
        _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
    ext
    rw [permAFun_lt_val P bs1 _ hlt2, permAFun_lt_val P (bs2 + bs1) a ha]
    have hdiv : (permAFun P bs2 a).1 / P.N_buf = a.1 / P.N_buf := by
      rw [permAFun_lt_val P bs2 a ha]
      exact nat_mul_add_div_self _ _ _ hN_pos (Fin.isLt _)
    have hmod : (permAFun P bs2 a).1 % P.N_buf = (aB + bs2).1 := by
      rw [permAFun_lt_val P bs2 a ha]
      exact nat_mul_add_mod_self _ _ _ (Fin.isLt _)
    have hb_eq : (⟨(permAFun P bs2 a).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) =
        aB + bs2 := Fin.ext hmod
    rw [hdiv, hb_eq, add_assoc]
  · have hge2 : ¬ (permAFun P bs2 a).1 < P.q * P.N_buf := by
      rw [permAFun_ge_val P bs2 a ha]; exact ha
    ext; rw [permAFun_ge_val P bs1 _ hge2, permAFun_ge_val P bs2 a ha,
      permAFun_ge_val P (bs2 + bs1) a ha]

private lemma permAFun_zero (P : CompilerParams) [NeZero P.N_buf]
    (a : Fin (2 * (P.q * P.N_buf))) : permAFun P 0 a = a := by
  by_cases ha : a.1 < P.q * P.N_buf
  · ext
    rw [permAFun_lt_val P 0 a ha, add_zero]
    exact Nat.div_add_mod' a.1 P.N_buf
  · ext; exact permAFun_ge_val P 0 a ha

private def permAShift (P : CompilerParams) (bs : Fin P.N_buf) :
    Equiv.Perm (Fin (2 * (P.q * P.N_buf))) :=
  have : NeZero P.N_buf := ⟨P.N_buf_bounds.1.ne'⟩
  { toFun := permAFun P bs
    invFun := permAFun P (0 - bs)
    left_inv := fun a => by rw [permAFun_comp, fin_add_sub_cancel_self, permAFun_zero]
    right_inv := fun a => by rw [permAFun_comp, fin_sub_add_cancel, permAFun_zero] }

private lemma permAShift_lt_val (P : CompilerParams) (bs : Fin P.N_buf)
    (a : Fin (2 * (P.q * P.N_buf))) (ha : a.1 < P.q * P.N_buf) :
    (permAShift P bs a).1 =
      (a.1 / P.N_buf) * P.N_buf +
        ((⟨a.1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩ : Fin P.N_buf) + bs).1 :=
  permAFun_lt_val P bs a ha

private lemma permAShift_ge_val (P : CompilerParams) (bs : Fin P.N_buf)
    (a : Fin (2 * (P.q * P.N_buf))) (ha : ¬ a.1 < P.q * P.N_buf) :
    (permAShift P bs a).1 = a.1 :=
  permAFun_ge_val P bs a ha

private lemma shiftPermX_bufCost_eq (P : CompilerParams) (s x : Fin P.M)
    (a : Fin (2 * (P.q * P.N_buf))) (ha : a.1 < P.q * P.N_buf) :
    let hN_pos := P.N_buf_bounds.1
    let bs : Fin P.N_buf := ⟨s.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
    bufCostQ P ⟨(shiftPermX P s x).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
        ⟨(permAShift P bs a).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ =
      bufCostQ P ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
        ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ := by
  intro hN_pos bs
  have hx_mod : (shiftPermX P s x).1 % P.N_buf =
      (⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1 := by
    rw [shiftPermX_val]
    exact nat_mul_add_mod_self _ _ _ (Fin.isLt _)
  have ha_mod : (permAShift P bs a).1 % P.N_buf =
      (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1 := by
    rw [permAShift_lt_val P bs a ha]
    exact nat_mul_add_mod_self _ _ _ (Fin.isLt _)
  have hx_fin : (⟨(shiftPermX P s x).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) =
      ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs := Fin.ext hx_mod
  have ha_fin : (⟨(permAShift P bs a).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) =
      ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs := Fin.ext ha_mod
  rw [hx_fin, ha_fin]
  unfold bufCostQ
  dsimp only
  let xb : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
  let ab : Fin P.N_buf := ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
  have hsub_mod : ((xb + bs).1 + P.N_buf - (ab + bs).1) % P.N_buf =
      (xb.1 + P.N_buf - ab.1) % P.N_buf := by
    have hxb' : (xb + bs).1 = (xb.1 + bs.1) % P.N_buf := Fin.val_add xb bs
    have hab' : (ab + bs).1 = (ab.1 + bs.1) % P.N_buf := Fin.val_add ab bs
    have h1 : (xb.1 + bs.1) % P.N_buf < P.N_buf := Nat.mod_lt _ hN_pos
    have h2 : (ab.1 + bs.1) % P.N_buf < P.N_buf := Nat.mod_lt _ hN_pos
    have hmod1 := Nat.div_add_mod' (xb.1 + bs.1) P.N_buf
    have hmod2 := Nat.div_add_mod' (ab.1 + bs.1) P.N_buf
    have hdiff_eq : (xb + bs).1 + P.N_buf - (ab + bs).1 +
        ((xb.1 + bs.1) / P.N_buf + 2) * P.N_buf =
        (xb.1 + P.N_buf - ab.1) + ((ab.1 + bs.1) / P.N_buf + 2) * P.N_buf := by
      rw [hxb', hab', Nat.add_mul, Nat.add_mul]
      have hxb_lt := xb.2; have hab_lt := ab.2
      omega
    have hleft := Nat.add_mul_mod_self_right ((xb + bs).1 + P.N_buf - (ab + bs).1)
      ((xb.1 + bs.1) / P.N_buf + 2) P.N_buf
    have hright := Nat.add_mul_mod_self_right (xb.1 + P.N_buf - ab.1)
      ((ab.1 + bs.1) / P.N_buf + 2) P.N_buf
    rw [← hleft, ← hright, hdiff_eq]
  simp only [hsub_mod]

private lemma shiftPermX_mainCost_pair_eq (T : PermTest) (P : CompilerParams)
    (s x : Fin P.M) (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (aM : ℕ)
    (hq_lt : q.1 < P.M0 * P.M0) :
    let ms := s.1 / P.N_buf
    let σM := shiftPermM P (mainRaw P ms) (mainSig P ms) (mainTag P ms)
    let mx : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩
    mainQuestionCostQ T P (σM mx).1 (permQShift P σM q).1 aM =
      mainQuestionCostQ T P mx.1 q.1 aM := by
  intro ms σM mx
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  let dRaw := mainRaw P ms
  let dSig := mainSig P ms
  let dTag := mainTag P ms
  let m1 : Fin P.M0 := ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq_lt⟩
  let m2 : Fin P.M0 := ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩
  have hq'_val := permQShift_lt_val P σM q hq_lt
  dsimp only at hq'_val
  have hq'_lt : (permQShift P σM q).1 < P.M0 * P.M0 := by
    rw [hq'_val]
    calc
      _ < (σM m1).1 * P.M0 + P.M0 := Nat.add_lt_add_left (Fin.isLt _) _
      _ = ((σM m1).1 + 1) * P.M0 := by ring
      _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ (Fin.isLt _)
  have hq'_div : (permQShift P σM q).1 / P.M0 = (σM m1).1 := by
    rw [hq'_val]; exact nat_mul_add_div_self _ _ _ hM0_pos (Fin.isLt _)
  have hq'_mod : (permQShift P σM q).1 % P.M0 = (σM m2).1 := by
    rw [hq'_val]; exact nat_mul_add_mod_self _ _ _ (Fin.isLt _)
  unfold mainQuestionCostQ
  simp only [hq'_lt, ↓reduceIte, hq_lt]
  rw [hq'_div, hq'_mod]
  change (if (σM m1).1 ≠ (σM m2).1 ∧
        ∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r then
        if aM = 0 ∧ (σM mx).1 = (σM m1).1 ∨ 0 < aM ∧ (σM mx).1 = (σM m2).1 then
          2 * pairHeightQ P (σM m1).1 (σM m2).1 else 0 else 0) =
      if m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r then
        if aM = 0 ∧ mx.1 = m1.1 ∨ 0 < aM ∧ mx.1 = m2.1 then
          2 * pairHeightQ P m1.1 m2.1 else 0 else 0
  have hne_iff : ((σM m1).1 ≠ (σM m2).1 ∧
      ∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r) ↔
      (m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r) := by
    have h1 : (σM m1).1 ≠ (σM m2).1 ↔ m1.1 ≠ m2.1 := by
      rw [ne_eq, ne_eq, ← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
    have h2 : (∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r) ↔
        ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r := by
      refine forall_congr' (fun r => ?_)
      rw [(shiftPermM_fields P dRaw dSig dTag m1).1 r,
        (shiftPermM_fields P dRaw dSig dTag m2).1 r]
      simp only [add_left_inj]
    exact and_congr h1 h2
  have hp_eq : pairHeightQ P (σM m1).1 (σM m2).1 = pairHeightQ P m1.1 m2.1 := by
    unfold pairHeightQ
    refine congrArg (fun s => (P.B : ℚ) + (1 / 2 : ℚ) * s) ?_
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [(shiftPermM_fields P dRaw dSig dTag m1).2.1 ℓ,
      (shiftPermM_fields P dRaw dSig dTag m2).2.1 ℓ]
    simp only [add_left_inj]
  have hmeq1 : (σM mx).1 = (σM m1).1 ↔ mx.1 = m1.1 := by
    rw [← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
  have hmeq2 : (σM mx).1 = (σM m2).1 ↔ mx.1 = m2.1 := by
    rw [← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
  by_cases hc : m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r
  · have hc' : (σM m1).1 ≠ (σM m2).1 ∧
        ∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r := hne_iff.mpr hc
    simp only [iff_true_intro hc', iff_true_intro hc, ↓reduceIte, hp_eq, hmeq1, hmeq2]
  · have hc' : ¬ ((σM m1).1 ≠ (σM m2).1 ∧
        ∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r) :=
      fun h => hc (hne_iff.mp h)
    simp only [iff_false_intro hc', iff_false_intro hc, ↓reduceIte]

private lemma shiftPermX_mainCost_probe_eq (T : PermTest) (P : CompilerParams)
    (s x : Fin P.M) (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (aM : ℕ)
    (hq_ge : ¬ q.1 < P.M0 * P.M0) (haM : aM < P.q) :
    let ms := s.1 / P.N_buf
    let σM := shiftPermM P (mainRaw P ms) (mainSig P ms) (mainTag P ms)
    let mx : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2
      (Nat.mul_comm _ _))⟩
    mainQuestionCostQ T P (σM mx).1 (permQShift P σM q).1 aM =
      mainQuestionCostQ T P mx.1 q.1 aM := by
  intro ms σM mx
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have : NeZero P.q := ⟨hq_pos.ne'⟩
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  let dRaw := mainRaw P ms
  let dSig := mainSig P ms
  let dTag := mainTag P ms
  have hq'_val := permQShift_ge_val P σM q hq_ge
  dsimp only at hq'_val
  have hq'_ge : ¬ (permQShift P σM q).1 < P.M0 * P.M0 := by rw [hq'_val]; omega
  let xs : Fin P.q → Fin P.M0 := natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0)
  let xs' : Fin P.q → Fin P.M0 := fun r => σM (xs r)
  have hxs'_eq : natToTuple hM0_pos P.q ((permQShift P σM q).1 - P.M0 * P.M0) = xs' := by
    rw [hq'_val]
    rw [show P.M0 * P.M0 + tupleToNat P.M0 P.q (fun r => σM (xs r)) - P.M0 * P.M0 =
        tupleToNat P.M0 P.q (fun r => σM (xs r)) from by omega]
    exact natToTuple_tupleToNat hM0_pos P.q _
  unfold mainQuestionCostQ
  simp only [hq'_ge, ↓reduceIte, hq_ge]
  rw [hxs'_eq]
  change (if isValidProbe P xs' = true then
      if h : aM < P.q then
        if (xs' ⟨aM, h⟩).1 = (σM mx).1 then (P.q : ℚ) * probeHeightQ T P xs' else 0
      else 0 else 0) =
    (if isValidProbe P xs = true then
      if h : aM < P.q then
        if (xs ⟨aM, h⟩).1 = mx.1 then (P.q : ℚ) * probeHeightQ T P xs else 0
      else 0 else 0)
  let σRaw : Fin 4 → Equiv.Perm (Fin P.q) := fun r =>
    { toFun := fun v => v + dRaw r
      invFun := fun v => v - dRaw r
      left_inv := fun v => fin_add_sub_cancel v (dRaw r)
      right_inv := fun v => fin_sub_add_cancel v (dRaw r) }
  let σSig : Fin P.lSig → Equiv.Perm (Fin P.q) := fun ℓ =>
    { toFun := fun v => v + dSig ℓ
      invFun := fun v => v - dSig ℓ
      left_inv := fun v => fin_add_sub_cancel v (dSig ℓ)
      right_inv := fun v => fin_sub_add_cancel v (dSig ℓ) }
  let σTag : Equiv.Perm (Fin P.T_tag) :=
    { toFun := fun v => v + dTag
      invFun := fun v => v - dTag
      left_inv := fun v => fin_add_sub_cancel v dTag
      right_inv := fun v => fin_sub_add_cancel v dTag }
  have hraw_s : ∀ r0 r, mainRaw P (xs' r).1 r0 = σRaw r0 (mainRaw P (xs r).1 r0) := fun r0 r =>
    (shiftPermM_fields P dRaw dSig dTag (xs r)).1 r0
  have hsig_ℓ : ∀ ℓ r, mainSig P (xs' r).1 ℓ = σSig ℓ (mainSig P (xs r).1 ℓ) := fun ℓ r =>
    (shiftPermM_fields P dRaw dSig dTag (xs r)).2.1 ℓ
  have htag_r : ∀ r, mainTag P (xs' r).1 = σTag (mainTag P (xs r).1) := fun r =>
    (shiftPermM_fields P dRaw dSig dTag (xs r)).2.2
  have hval_eq : isValidProbe P xs' = isValidProbe P xs := by
    unfold isValidProbe
    have h1 : (∀ r1 r2 : Fin P.q, mainTag P (xs' r1).1 = mainTag P (xs' r2).1 → r1 = r2) ↔
        (∀ r1 r2 : Fin P.q, mainTag P (xs r1).1 = mainTag P (xs r2).1 → r1 = r2) := by
      simp only [htag_r, σTag.apply_eq_iff_eq]
    have h2 : (∀ s0 : Fin 4,
        isPureTuple P.q hq_pos (fun r => mainRaw P (xs' r).1 s0) = true ∨
        isLatinTuple P.q (fun r => mainRaw P (xs' r).1 s0) = true) ↔
        (∀ s0 : Fin 4,
        isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 s0) = true ∨
        isLatinTuple P.q (fun r => mainRaw P (xs r).1 s0) = true) := by
      refine forall_congr' (fun s0 => ?_)
      have hp : (fun r => mainRaw P (xs' r).1 s0) = fun r => σRaw s0 (mainRaw P (xs r).1 s0) :=
        funext (hraw_s s0)
      rw [hp, isPureTuple_perm hq_pos (σRaw s0), isLatinTuple_perm (σRaw s0)]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2]
  rw [hval_eq]
  by_cases hv : isValidProbe P xs = true
  · simp only [hv, ↓reduceIte, haM]
    have hmeq : (xs' ⟨aM, haM⟩).1 = (σM mx).1 ↔ (xs ⟨aM, haM⟩).1 = mx.1 := by
      dsimp [xs']
      rw [← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
    have hprobe_eq : probeHeightQ T P xs' = probeHeightQ T P xs := by
      unfold probeHeightQ
      have hVs : ∀ ℓ, V_empQ P.q (fun r => mainSig P (xs' r).1 ℓ) =
          V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) := fun ℓ => by
        rw [show (fun r => mainSig P (xs' r).1 ℓ) = fun r => σSig ℓ (mainSig P (xs r).1 ℓ)
          from funext (hsig_ℓ ℓ), V_empQ_perm]
      have hVr : ∀ s0, V_empQ P.q (fun r => mainRaw P (xs' r).1 s0) =
          V_empQ P.q (fun r => mainRaw P (xs r).1 s0) := fun s0 => by
        rw [show (fun r => mainRaw P (xs' r).1 s0) = fun r => σRaw s0 (mainRaw P (xs r).1 s0)
          from funext (hraw_s s0), V_empQ_perm]
      have hpsi : probePsiQ T P xs' = probePsiQ T P xs := by
        unfold probePsiQ
        have hnear : (List.finRange P.lSig).all (fun ℓ =>
            isNearPrototypeQ P.q (fun r => mainSig P (xs' r).1 ℓ)) =
            (List.finRange P.lSig).all (fun ℓ =>
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) := by
          refine congrArg (List.all (List.finRange P.lSig)) (funext (fun ℓ => ?_))
          rw [show (fun r => mainSig P (xs' r).1 ℓ) = fun r => σSig ℓ (mainSig P (xs r).1 ℓ)
            from funext (hsig_ℓ ℓ), isNearPrototypeQ_perm]
        have hFs : ∀ ℓ, F_empQ P.q (fun r => mainSig P (xs' r).1 ℓ) =
            F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) := fun ℓ => by
          rw [show (fun r => mainSig P (xs' r).1 ℓ) = fun r => σSig ℓ (mainSig P (xs r).1 ℓ)
            from funext (hsig_ℓ ℓ), F_empQ_perm]
        have hFr : ∀ s0, F_empQ P.q (fun r => mainRaw P (xs' r).1 s0) =
            F_empQ P.q (fun r => mainRaw P (xs r).1 s0) := fun s0 => by
          rw [show (fun r => mainRaw P (xs' r).1 s0) = fun r => σRaw s0 (mainRaw P (xs r).1 s0)
            from funext (hraw_s s0), F_empQ_perm]
        have hpure : isPureTuple P.q hq_pos (fun r => mainRaw P (xs' r).1 3) =
            isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 3) := by
          rw [show (fun r => mainRaw P (xs' r).1 3) = fun r => σRaw 3 (mainRaw P (xs r).1 3)
            from funext (hraw_s 3), isPureTuple_perm]
        dsimp only
        simp only [hnear, hpure]
        simp_rw [hFs, hFr]
        by_cases hnear_b : (List.finRange P.lSig).all
            (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true
        · have hnb : (!(List.finRange P.lSig).all
              (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ))) = false := by
            rw [hnear_b]; rfl
          simp only [hnb, Bool.false_eq_true, ↓reduceIte]
          by_cases hp3 : isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 3) = true
          · simp only [hp3, ↓reduceIte]
          · simp only [iff_false_intro hp3, ↓reduceIte]
            have hv_raw3 : isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 3) = true ∨
                isLatinTuple P.q (fun r => mainRaw P (xs r).1 3) = true := by
              have h1' := hv; unfold isValidProbe at h1'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
              exact h1'.2 3
            have hlat3 : isLatinTuple P.q (fun r => mainRaw P (xs r).1 3) = true := by
              rcases hv_raw3 with h3p | h3l
              · exfalso; exact hp3 h3p
              · exact h3l
            unfold isLatinTuple at hlat3
            rw [decide_eq_true_eq] at hlat3
            let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
            have hobs_lt : ∀ obs_xs : Fin P.q → Fin P.M0, ∀ t : Fin P.q,
                probeObservedMarker P obs_xs t.1 < P.q := fun obs_xs t => by
              unfold probeObservedMarker
              cases (List.finRange P.q).find?
                  (fun r => decide ((mainRaw P (obs_xs r).1 3).1 = t.1)) with
              | none => exact hq_pos
              | some r => exact (mainSig P (obs_xs r).1 mIdx).2
            have hrel : ∀ t : Fin P.q,
                probeObservedMarker P xs' ((t.1 + (dRaw 3).1) % P.q) =
                  (probeObservedMarker P xs t.1 + (dSig mIdx).1) % P.q := by
              intro t
              unfold probeObservedMarker
              have hpred : ∀ r : Fin P.q,
                  decide ((mainRaw P (xs' r).1 3).1 = (t.1 + (dRaw 3).1) % P.q) =
                  decide ((mainRaw P (xs r).1 3).1 = t.1) := fun r => by
                have hraw_eq : mainRaw P (xs' r).1 3 = mainRaw P (xs r).1 3 + dRaw 3 :=
                  (shiftPermM_fields P dRaw dSig dTag (xs r)).1 3
                rw [Bool.eq_iff_iff]
                simp only [decide_eq_true_eq]
                rw [← Fin.val_add t (dRaw 3)]
                rw [show ((mainRaw P (xs' r).1 3).1 = (t + dRaw 3).1) ↔
                    mainRaw P (xs' r).1 3 = t + dRaw 3 from Fin.ext_iff.symm, hraw_eq,
                  show ((mainRaw P (xs r).1 3).1 = t.1) ↔
                    mainRaw P (xs r).1 3 = t from Fin.ext_iff.symm]
                exact add_left_inj (dRaw 3)
              simp_rw [hpred]
              obtain ⟨r0, hr0⟩ := hlat3 t
              cases hf : (List.finRange P.q).find?
                  (fun r => decide ((mainRaw P (xs r).1 3).1 = t.1)) with
              | none =>
                have hnone := list_find?_eq_none _ _ hf r0 (List.mem_finRange r0)
                have htrue : decide ((mainRaw P (xs r0).1 3).1 = t.1) = true :=
                  decide_eq_true (congrArg Fin.val hr0)
                rw [htrue] at hnone
                cases hnone
              | some r =>
                dsimp
                have hsig_eq : mainSig P (xs' r).1 mIdx =
                    mainSig P (xs r).1 mIdx + dSig mIdx :=
                  (shiftPermM_fields P dRaw dSig dTag (xs r)).2.1 mIdx
                exact (congrArg Fin.val hsig_eq).trans (Fin.val_add _ _)
            have hfind_eq := findAffineDatum_shift_eq P.q P.mWords hq_pos (dRaw 3).1
              (dSig mIdx).1 (probeObservedMarker P xs) (probeObservedMarker P xs')
              (hobs_lt xs) (hobs_lt xs') hrel
            rw [hfind_eq]
        · simp only [hnear_b, Bool.not_false, ↓reduceIte]
      simp_rw [hVs, hVr, hpsi]
    simp only [hmeq, hprobe_eq]
  · simp [hv]

private lemma shiftPermX_table_equiv_aux (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX_eq : L.X = P.M) (hQ_eq : L.Q = P.M0 * P.M0 + P.M0 ^ P.q)
    (hA_eq : L.A = 2 * (P.q * P.N_buf))
    (hc : ∀ x q a, L.c x q a = permTestToLossTable_c T P
      (Fin.cast hX_eq x) (Fin.cast hQ_eq q) (Fin.cast hA_eq a))
    (s : Fin P.M) :
    ∃ (qShift : Equiv.Perm (Fin L.Q)) (aShift : Fin L.Q → Equiv.Perm (Fin L.A)),
      ∀ (x : Fin P.M) (q : Fin L.Q) (a : Fin L.A),
        L.c (Fin.cast hX_eq.symm (shiftPermX P s x)) (qShift q) (aShift q a) =
          L.c (Fin.cast hX_eq.symm x) q a := by
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  let ms := s.1 / P.N_buf
  let bs : Fin P.N_buf := ⟨s.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
  let σM := shiftPermM P (mainRaw P ms) (mainSig P ms) (mainTag P ms)
  let qShift : Equiv.Perm (Fin L.Q) := permCast hQ_eq (permQShift P σM)
  let aShift : Fin L.Q → Equiv.Perm (Fin L.A) := fun _ => permCast hA_eq (permAShift P bs)
  refine ⟨qShift, aShift, fun x q a => ?_⟩
  rw [hc (Fin.cast hX_eq.symm (shiftPermX P s x)) (qShift q) (aShift q a),
    hc (Fin.cast hX_eq.symm x) q a]
  have hx1 : Fin.cast hX_eq (Fin.cast hX_eq.symm (shiftPermX P s x)) = shiftPermX P s x :=
    Fin.ext ((fin_val_cast_p3b _ _).trans (fin_val_cast_p3b _ _))
  have hx2 : Fin.cast hX_eq (Fin.cast hX_eq.symm x) = x :=
    Fin.ext ((fin_val_cast_p3b _ _).trans (fin_val_cast_p3b _ _))
  have hq_c : Fin.cast hQ_eq (qShift q) = permQShift P σM (Fin.cast hQ_eq q) :=
    permCast_cast hQ_eq (permQShift P σM) q
  have ha_c : Fin.cast hA_eq (aShift q a) = permAShift P bs (Fin.cast hA_eq a) :=
    permCast_cast hA_eq (permAShift P bs) a
  rw [hx1, hx2, hq_c, ha_c]
  let q' := Fin.cast hQ_eq q
  let a' := Fin.cast hA_eq a
  change permTestToLossTable_c T P (shiftPermX P s x) (permQShift P σM q') (permAShift P bs a') =
    permTestToLossTable_c T P x q' a'
  unfold permTestToLossTable_c
  dsimp only
  by_cases ha : a'.1 < P.q * P.N_buf
  · have haM : a'.1 / P.N_buf < P.q :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ha (Nat.mul_comm _ _))
    have ha_shift_lt : (permAShift P bs a').1 < P.q * P.N_buf := by
      rw [permAShift_lt_val P bs a' ha]
      calc
        _ < (a'.1 / P.N_buf) * P.N_buf + P.N_buf := Nat.add_lt_add_left (Fin.isLt _) _
        _ = (a'.1 / P.N_buf + 1) * P.N_buf := by ring
        _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
    simp only [ha_shift_lt, ↓reduceIte, ha]
    have hx_div : (shiftPermX P s x).1 / P.N_buf =
        (σM ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2
          (Nat.mul_comm _ _))⟩).1 := by
      rw [shiftPermX_val]
      exact nat_mul_add_div_self _ _ _ hN_pos (Fin.isLt _)
    have ha_div : (permAShift P bs a').1 / P.N_buf = a'.1 / P.N_buf := by
      rw [permAShift_lt_val P bs a' ha]
      exact nat_mul_add_div_self _ _ _ hN_pos (Fin.isLt _)
    rw [hx_div, ha_div]
    have hbuf := shiftPermX_bufCost_eq P s x a' ha
    have hmain : mainQuestionCostQ T P (σM ⟨x.1 / P.N_buf,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2 (Nat.mul_comm _ _))⟩).1
        (permQShift P σM q').1 (a'.1 / P.N_buf) =
        mainQuestionCostQ T P (x.1 / P.N_buf) q'.1 (a'.1 / P.N_buf) := by
      by_cases hq_lt : q'.1 < P.M0 * P.M0
      · exact shiftPermX_mainCost_pair_eq T P s x q' (a'.1 / P.N_buf) hq_lt
      · exact shiftPermX_mainCost_probe_eq T P s x q' (a'.1 / P.N_buf) hq_lt haM
    rw [hmain, hbuf]
  · have ha_shift_ge : ¬ (permAShift P bs a').1 < P.q * P.N_buf := by
      rw [permAShift_ge_val P bs a' ha]; exact ha
    simp only [ha_shift_ge, ↓reduceIte, ha]

private lemma shiftPermX_table_equiv (T : PermTest) (D r0 rt : ℚ)
    (s : Fin (permTestToLossTable T D r0 rt).X) :
    let L := permTestToLossTable T D r0 rt
    let P := compilerParamsOf T D r0 rt
    ∃ (qShift : Equiv.Perm (Fin L.Q)) (aShift : Fin L.Q → Equiv.Perm (Fin L.A)),
      ∀ x q a, L.c (shiftPermX P s x) (qShift q) (aShift q a) = L.c x q a := by
  intro L P
  have hX_eq := permTestToLossTable_X T D r0 rt
  have hQ_eq := permTestToLossTable_Q T D r0 rt
  have hA_eq := permTestToLossTable_A T D r0 rt
  obtain ⟨qShift, aShift, h⟩ := shiftPermX_table_equiv_aux T P L hX_eq hQ_eq hA_eq
    (fun x q a => permTestToLossTable_c_eq T D r0 rt rfl hX_eq hQ_eq hA_eq x q a) s
  refine ⟨qShift, aShift, fun x q a => ?_⟩
  have hx : (Fin.cast hX_eq.symm x : Fin L.X) = x := Fin.ext (fin_val_cast_p3b _ _)
  have hxs : (Fin.cast hX_eq.symm (shiftPermX P s x) : Fin L.X) = shiftPermX P s x :=
    Fin.ext (fin_val_cast_p3b _ _)
  have h1 := h x q a
  rwa [hx, hxs] at h1

private lemma hasJCoverSize_of_feasible_shift_orbit_aux (L : LossTable)
    (σ : Fin L.X → Equiv.Perm (Fin L.X))
    (hσ_trans : ∀ x0 y : Fin L.X, ∃! s : Fin L.X, σ s x0 = y)
    (hσ_equiv : ∀ s : Fin L.X,
      ∃ (qShift : Equiv.Perm (Fin L.Q)) (aShift : Fin L.Q → Equiv.Perm (Fin L.A)),
        ∀ x q a, L.c (σ s x) (qShift q) (aShift q a) = L.c x q a)
    {D : ℚ} (_hD0 : 0 ≤ D) (b : ℕ+) (B : Finset (Word L.X b.1))
    (hB : B.Nonempty) (dec : JDecoder L b.1) (hfeas : IsJFeasible L b D B dec) :
    ∃ K : ℕ, 1 ≤ K ∧
      K ≤ Nat.ceil ((Real.log ((L.X ^ b.1 : ℕ) : ℝ) + 1) /
        ((B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ))) ∧
      HasJCoverSize L b D K := by
  classical
  let covers : Word L.X b.1 → Word L.X b.1 → Prop := fun τ u =>
    (fun i => (σ (τ i)).symm (u i)) ∈ B
  let π : Word L.X b.1 → ℝ := fun _ => 1 / ((L.X ^ b.1 : ℕ) : ℝ)
  have hcard_W : Fintype.card (Word L.X b.1) = L.X ^ b.1 := by
    simp [Fintype.card_fin]
  have hW_pos : (0 : ℝ) < ((L.X ^ b.1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos L.hX b.1)
  have hπ : IsProbDist π := by
    refine ⟨fun _ => by positivity, ?_⟩
    dsimp only [π]
    rw [Finset.sum_const, Finset.card_univ, hcard_W, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ hW_pos.ne']
  let p_min : ℝ := (B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)
  have hp0 : 0 < p_min := div_pos (Nat.cast_pos.mpr hB.card_pos) hW_pos
  have hp1 : p_min ≤ 1 := by
    rw [div_le_one hW_pos]
    have hle : B.card ≤ (Finset.univ : Finset (Word L.X b.1)).card := Finset.card_le_univ B
    rw [Finset.card_univ, hcard_W] at hle
    exact_mod_cast hle
  have hcov_prob : ∀ u ∈ (Finset.univ : Finset (Word L.X b.1)),
      p_min ≤ ∑ τ : Word L.X b.1, if covers τ u then π τ else 0 := by
    intro u _
    let f : Word L.X b.1 → Word L.X b.1 := fun w0 i =>
      Classical.choose (hσ_trans (w0 i) (u i)).exists
    have hf_spec : ∀ w0 i, σ (f w0 i) (w0 i) = u i := fun w0 i =>
      Classical.choose_spec (hσ_trans (w0 i) (u i)).exists
    have hf_inj : Set.InjOn f (B : Set (Word L.X b.1)) := by
      intro w1 _ w2 _ hfeq
      ext1 i
      have h1 := hf_spec w1 i
      have h2 := hf_spec w2 i
      have hs : f w1 i = f w2 i := congrFun hfeq i
      rw [← hs] at h2
      exact (σ (f w1 i)).injective (h1.trans h2.symm)
    have hf_mem : ∀ w0 ∈ B, f w0 ∈ Finset.univ.filter (fun τ => covers τ u) := by
      intro w0 hw0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [covers]
      have heq : (fun i => (σ (f w0 i)).symm (u i)) = w0 := by
        ext1 i; exact (σ (f w0 i)).symm_apply_eq.mpr (hf_spec w0 i).symm
      rwa [heq]
    have hcard_le : B.card ≤ (Finset.univ.filter (fun τ => covers τ u)).card :=
      Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hsum_eq : (∑ τ : Word L.X b.1, if covers τ u then π τ else 0) =
        ((Finset.univ.filter (fun τ => covers τ u)).card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ) := by
      rw [← Finset.sum_filter]
      simp [π, div_eq_mul_inv]
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hW_pos.le
  have : Nonempty (Fin L.X) := ⟨⟨0, L.hX⟩⟩
  obtain ⟨K, hK1, hKle, cs, hcs⟩ := exists_greedy_cover covers π hπ Finset.univ
    Finset.univ_nonempty p_min hp0 hp1 hcov_prob
  refine ⟨K, hK1, ?_, hK1, fun k => Finset.univ.filter (covers (cs k)), ?_, ?_⟩
  · have hcard : ((Finset.univ : Finset (Word L.X b.1)).card : ℝ) = ((L.X ^ b.1 : ℕ) : ℝ) := by
      rw [Finset.card_univ, hcard_W]
    rw [hcard] at hKle
    dsimp only [p_min] at hKle
    exact hKle
  · intro u
    obtain ⟨k, hk⟩ := hcs u (Finset.mem_univ u)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hk⟩⟩
  · intro k
    let τ := cs k
    let qs (i : Fin b.1) := Classical.choose (hσ_equiv (τ i))
    let as (i : Fin b.1) :=
      Classical.choose (Classical.choose_spec (hσ_equiv (τ i)))
    have hcs_eq : ∀ i x q a,
        L.c (σ (τ i) x) (qs i q) (as i q a) = L.c x q a := fun i =>
      Classical.choose_spec
        (Classical.choose_spec (hσ_equiv (τ i)))
    let dec' : JDecoder L b.1 := fun q i =>
      let q' : Fin L.Q := (qs i).symm (q i)
      let p0 := dec (fun j => (qs j).symm (q j)) i
      { probs := fun a => p0.probs ((as i q').symm a)
        nonneg := fun a => p0.nonneg _
        sum_one := by
          rw [Equiv.sum_comp (as i q').symm p0.probs]
          exact p0.sum_one }
    refine ⟨dec', fun x hx q => ?_⟩
    have hx_mem : (fun i => (σ (τ i)).symm (x i)) ∈ B :=
      (Finset.mem_filter.mp hx).2
    let x0 : Word L.X b.1 := fun i => (σ (τ i)).symm (x i)
    let q0 : Fin b.1 → Fin L.Q := fun i => (qs i).symm (q i)
    have hfeas0 := hfeas x0 hx_mem q0
    have hsum_eq : (∑ i : Fin b.1, ∑ a : Fin L.A, (dec' q i).probs a * (L.c (x i) (q i) a : ℝ)) =
        ∑ i : Fin b.1, ∑ a0 : Fin L.A, (dec q0 i).probs a0 * (L.c (x0 i) (q0 i) a0 : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Equiv.sum_comp (as i (q0 i))]
      refine Finset.sum_congr rfl (fun a0 _ => ?_)
      have hx_eq : x i = σ (τ i) (x0 i) :=
        ((σ (τ i)).apply_symm_apply (x i)).symm
      have hq_eq : q i = qs i (q0 i) := ((qs i).apply_symm_apply (q i)).symm
      have hval_eq : L.c (x i) (q i) ((as i (q0 i)) a0) = L.c (x0 i) (q0 i) a0 := by
        conv_lhs => rw [hx_eq, hq_eq]
        exact hcs_eq i (x0 i) (q0 i) a0
      have hq'_eq : (qs i).symm (q i) = q0 i := rfl
      have hq0_eq : (fun j : Fin b.1 => (qs j).symm (q j)) = q0 := rfl
      dsimp only [dec']
      rw [hq'_eq, hq0_eq, Equiv.symm_apply_apply, hval_eq]
    rw [hsum_eq]
    exact hfeas0

private lemma hasJCoverSize_of_feasible_shift_orbit (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 ≤ D) (b : ℕ+) (B : Finset (Word (permTestToLossTable T D r0 rt).X b.1))
    (hB : B.Nonempty) (dec : JDecoder (permTestToLossTable T D r0 rt) b.1)
    (hfeas : IsJFeasible (permTestToLossTable T D r0 rt) b D B dec) :
    ∃ K : ℕ, 1 ≤ K ∧
      K ≤ Nat.ceil ((Real.log (((permTestToLossTable T D r0 rt).X ^ b.1 : ℕ) : ℝ) + 1) /
        ((B.card : ℝ) / (((permTestToLossTable T D r0 rt).X ^ b.1 : ℕ) : ℝ))) ∧
      HasJCoverSize (permTestToLossTable T D r0 rt) b D K := by
  let L := permTestToLossTable T D r0 rt
  let P := compilerParamsOf T D r0 rt
  let σ : Fin L.X → Equiv.Perm (Fin L.X) := shiftPermX P
  exact hasJCoverSize_of_feasible_shift_orbit_aux L σ
    (shiftPermX_transitive_unique P) (shiftPermX_table_equiv T D r0 rt)
    hD0 b B hB dec hfeas

private lemma exists_colorDatum_of_pairs (m : ℕ) (f : Fin m → Fin 3 × Fin 3) :
    ∃ j : ℕ, j < 9 ^ m ∧ ∀ r : Fin m, colorPairAt j r.1 = f r := by
  let u : Fin m → Fin 9 := fun r => ⟨3 * (f r).1.1 + (f r).2.1, by
    have h1 := (f r).1.2; have h2 := (f r).2.2; omega⟩
  refine ⟨tupleToNat 9 m u, tupleToNat_lt (by norm_num) m u, fun r => ?_⟩
  unfold colorPairAt
  have hd : digitAt 9 (tupleToNat 9 m u) r.1 = (u r).1 :=
    digitAt_tupleToNat (by norm_num) m u r
  have hdiv : (tupleToNat 9 m u / 9 ^ r.1) % 9 = 3 * (f r).1.1 + (f r).2.1 := hd
  have h1 := (f r).1.2
  have h2 := (f r).2.2
  ext
  · dsimp only; rw [hdiv]; omega
  · dsimp only; rw [hdiv]; omega

private lemma colorMatchVec_of_pairs (m : ℕ) (f : Fin m → Fin 3 × Fin 3)
    (j : ℕ) (hj : ∀ r : Fin m, colorPairAt j r.1 = f r) :
    colorMatchVec m j = (List.finRange m).map (fun r => decide ((f r).1 = (f r).2)) := by
  unfold colorMatchVec
  have hr : List.range m = (List.finRange m).map Fin.val :=
    List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hr, List.map_map]
  refine List.map_congr_left (fun r _ => ?_)
  dsimp [Function.comp_apply, colorMatchBit]
  rw [hj r]

noncomputable def gibbsSigCost (P : CompilerParams) (ℓ : Fin P.lSig) (e : Fin P.q) : ℝ :=
  if e.1 = 0 then 0 else (P.aSig ℓ.1 : ℝ)

noncomputable def gibbsSigZ (P : CompilerParams) (ℓ : Fin P.lSig) : ℝ :=
  ∑ e : Fin P.q, (2 : ℝ) ^ (-gibbsSigCost P ℓ e)

noncomputable def gibbsSigProb (P : CompilerParams) (ℓ : Fin P.lSig) (e : Fin P.q) : ℝ :=
  (2 : ℝ) ^ (-gibbsSigCost P ℓ e) / gibbsSigZ P ℓ

lemma permTest_gibbs_sig_prop (P : CompilerParams) :
    (∀ ℓ, IsProbDist (gibbsSigProb P ℓ) ∧ ∀ e, 0 < gibbsSigProb P ℓ e) ∧
    (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) < 1 ∧
    (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) = log2 (P.Z_num : ℝ) - (P.Sa : ℝ) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqR_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq_pos
  let e0 : Fin P.q := ⟨0, hq_pos⟩
  have hZ_eq : ∀ ℓ : Fin P.lSig, gibbsSigZ P ℓ =
      ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
    intro ℓ
    unfold gibbsSigZ gibbsSigCost
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))))
      (Finset.mem_univ e0)
    have he0 : (2 : ℝ) ^ (-(if e0.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) = 1 := by
      simp [e0]
    have hrest : ∑ e ∈ Finset.univ.erase e0,
        (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
        ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
      have hconst : ∀ e ∈ Finset.univ.erase e0,
          (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
            1 / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
        intro e he
        have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
        simp only [hne, ↓reduceIte, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
        push_cast; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ e0), Finset.card_fin, nsmul_eq_mul, mul_one_div]
    rw [← hsplit, he0, hrest]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    have h1q : 1 ≤ P.q := by omega
    have h2le : 1 ≤ 2 ^ P.aSig ℓ.1 := Nat.one_le_two_pow
    have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
        ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
      rw [show 2 ^ P.aSig ℓ.1 + P.q - 1 = 2 ^ P.aSig ℓ.1 + (P.q - 1) from by omega]
      push_cast; rfl
    rw [hcast]
    field_simp [h2pos.ne']
  have hZ_pos : ∀ ℓ, 0 < gibbsSigZ P ℓ := fun ℓ => by
    rw [hZ_eq ℓ]
    have hq32 := P.q_ge_32
    have h2p := Nat.one_le_two_pow (n := P.aSig ℓ.1)
    have hnum : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (by linarith : 1 < 2 ^ P.aSig ℓ.1 + P.q)
    exact div_pos hnum (by positivity)
  refine ⟨fun ℓ => ⟨⟨fun e => div_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
      (hZ_pos ℓ).le, by
    dsimp [gibbsSigProb]; rw [← finset_sum_div]; exact div_self (hZ_pos ℓ).ne'⟩,
    fun e => div_pos (Real.rpow_pos_of_pos zero_lt_two _) (hZ_pos ℓ)⟩, ?_, ?_⟩
  · have hpow_cube : ∀ n : ℕ, 32 ≤ n → n ^ 3 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsq : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by
          have : m * (3 * m + 4) ≤ m * (m * m) := Nat.mul_le_mul_left m (by nlinarith)
          nlinarith
        calc
          (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
          _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left hsq _
          _ = 2 * m ^ 3 := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ']
    have hterm : ∀ ℓ : Fin P.lSig,
        (∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) ≤
          ((2 : ℝ) ^ (ℓ.1 + 4))⁻¹ := by
      intro ℓ
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun e : Fin P.q => gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) (Finset.mem_univ e0)
      have he0 : gibbsSigProb P ℓ e0 * gibbsSigCost P ℓ e0 = 0 := by
        simp [gibbsSigCost, e0]
      have hrest : ∑ e ∈ Finset.univ.erase e0, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e =
          ((P.q - 1 : ℕ) : ℝ) * (P.aSig ℓ.1 : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
        have hconst : ∀ e ∈ Finset.univ.erase e0,
            gibbsSigProb P ℓ e * gibbsSigCost P ℓ e =
              (P.aSig ℓ.1 : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
          intro e he
          have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
          unfold gibbsSigProb gibbsSigCost
          rw [hZ_eq ℓ]
          simp only [hne, ↓reduceIte, Real.rpow_neg zero_le_two, Real.rpow_natCast]
          have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
          have hq32 := P.q_ge_32
          have h2p := Nat.one_le_two_pow (n := P.aSig ℓ.1)
          have hnum : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_pos_of_lt (by linarith : 1 < 2 ^ P.aSig ℓ.1 + P.q)
          push_cast
          field_simp [h2pos.ne', hnum.ne']
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ e0), Finset.card_fin, nsmul_eq_mul]
        ring
      rw [← hsplit, he0, zero_add, hrest]
      have ha_ge : 32 ≤ P.aSig ℓ.1 := by
        unfold CompilerParams.aSig CompilerParams.wSig
        have h1 : 1 ≤ 2 ^ ℓ.1 := Nat.one_le_two_pow
        nlinarith [P.q_ge_32]
      have hpow_a := hpow_cube (P.aSig ℓ.1) ha_ge
      have hpow_l : 16 * 2 ^ ℓ.1 = 2 ^ (ℓ.1 + 4) := by rw [pow_add]; ring
      have hq_le_a : P.q - 1 ≤ P.aSig ℓ.1 := by
        unfold CompilerParams.aSig CompilerParams.wSig
        have h1 : 1 ≤ 2 ^ ℓ.1 := Nat.one_le_two_pow
        exact le_trans (Nat.sub_le P.q 1) (le_trans (by omega : P.q ≤ 64 * P.q)
          (Nat.le_mul_of_pos_right (64 * P.q) h1))
      have h2a_le : 2 ^ (ℓ.1 + 4) ≤ P.aSig ℓ.1 := by
        unfold CompilerParams.aSig CompilerParams.wSig
        rw [← hpow_l]
        have hq32 := P.q_ge_32
        exact Nat.mul_le_mul_right (2 ^ ℓ.1) (by omega : 16 ≤ 64 * P.q)
      have h1 : (P.q - 1) * P.aSig ℓ.1 * 2 ^ (ℓ.1 + 4) ≤ (P.aSig ℓ.1) ^ 3 := by
        calc
          (P.q - 1) * P.aSig ℓ.1 * 2 ^ (ℓ.1 + 4)
              ≤ P.aSig ℓ.1 * P.aSig ℓ.1 * P.aSig ℓ.1 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hq_le_a) h2a_le
          _ = (P.aSig ℓ.1) ^ 3 := by ring
      have hq1 : 1 ≤ P.q := by omega
      have hnat_le : (P.q - 1) * P.aSig ℓ.1 * 2 ^ (ℓ.1 + 4) ≤ 2 ^ P.aSig ℓ.1 + P.q - 1 := by
        have := le_trans h1 hpow_a
        omega
      have hq32 := P.q_ge_32
      have h2p := Nat.one_le_two_pow (n := P.aSig ℓ.1)
      have hnum : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt (by linarith : 1 < 2 ^ P.aSig ℓ.1 + P.q)
      rw [div_le_iff₀ hnum, mul_comm ((2 : ℝ) ^ (ℓ.1 + 4))⁻¹ _, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have hnatR : ((P.q - 1 : ℕ) : ℝ) * (P.aSig ℓ.1 : ℝ) * ((2 : ℝ) ^ (ℓ.1 + 4)) ≤
          ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by exact_mod_cast hnat_le
      linarith
    have hgeom : ∀ L : ℕ, ∑ ℓ ∈ Finset.range L, ((2 : ℝ) ^ (ℓ + 4))⁻¹ ≤
        1 / 8 - ((2 : ℝ) ^ (L + 3))⁻¹ := by
      intro L
      induction L with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : ((2 : ℝ) ^ (k + 3))⁻¹ = 2 * ((2 : ℝ) ^ (k + 4))⁻¹ := by
          have h2p : (2 : ℝ) ^ (k + 3) ≠ 0 := by positivity
          rw [show k + 4 = (k + 3) + 1 from by omega, pow_succ]
          field [h2p]
        have hstep2 : ((2 : ℝ) ^ (k + 1 + 3))⁻¹ = ((2 : ℝ) ^ (k + 4))⁻¹ := rfl
        linarith
    calc
      ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e
          ≤ ∑ ℓ : Fin P.lSig, ((2 : ℝ) ^ (ℓ.1 + 4))⁻¹ :=
            Finset.sum_le_sum (fun ℓ _ => hterm ℓ)
      _ = ∑ ℓ ∈ Finset.range P.lSig, ((2 : ℝ) ^ (ℓ + 4))⁻¹ :=
            Fin.sum_univ_eq_sum_range (fun ℓ : ℕ => ((2 : ℝ) ^ (ℓ + 4))⁻¹) P.lSig
      _ ≤ 1 / 8 - ((2 : ℝ) ^ (P.lSig + 3))⁻¹ := hgeom P.lSig
      _ < 1 := by
            have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ (P.lSig + 3))⁻¹ := by positivity
            linarith
  · have hprod_eq : ∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ =
        (P.Z_num : ℝ) / ((2 ^ P.Sa : ℕ) : ℝ) := by
      have h1 : ∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ =
          ∏ ℓ ∈ Finset.range P.lSig,
            ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ : ℕ) : ℝ) := by
        have h0 : ∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ =
            ∏ ℓ : Fin P.lSig,
              ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) :=
          Finset.prod_congr rfl (fun ℓ _ => hZ_eq ℓ)
        exact h0.trans (Fin.prod_univ_eq_prod_range
          (fun ℓ : ℕ => ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ : ℕ) : ℝ)) P.lSig)
      rw [h1, Finset.prod_div_distrib]
      congr 1
      · unfold CompilerParams.Z_num; push_cast; rfl
      · unfold CompilerParams.Sa
        clear h1 hZ_eq hZ_pos
        have hnat : ∏ ℓ ∈ Finset.range P.lSig, 2 ^ P.aSig ℓ =
            2 ^ ∑ ℓ ∈ Finset.range P.lSig, P.aSig ℓ := by
          induction P.lSig with
          | zero => simp
          | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_add, ih]
        exact_mod_cast hnat
    have hlog_prod : ∀ (L : ℕ) (f : ℕ → ℝ), (∀ i < L, 0 < f i) →
        log2 (∏ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range L, log2 (f i) := by
      intro L f hf
      induction L with
      | zero => simp
      | succ k ih =>
        have hpos_prod : 0 < ∏ i ∈ Finset.range k, f i :=
          Finset.prod_pos (fun i hi => hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        have hfk : 0 < f k := hf k (Nat.lt_succ_self k)
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        unfold log2
        rw [Real.log_mul hpos_prod.ne' hfk.ne', add_div]
        congr 1
        exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hsum_log : (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) =
        log2 (∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ) := by
      let f : ℕ → ℝ := fun ℓ =>
        ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ : ℕ) : ℝ)
      have hf : ∀ ℓ < P.lSig, 0 < f ℓ := fun ℓ _ => by
        dsimp [f]
        have hq32 := P.q_ge_32
        have h2p := Nat.one_le_two_pow (n := P.aSig ℓ)
        have hnum : (0 : ℝ) < ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_pos_of_lt (by linarith : 1 < 2 ^ P.aSig ℓ + P.q)
        exact div_pos hnum (by positivity)
      have hs : (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) =
          ∑ ℓ ∈ Finset.range P.lSig, log2 (f ℓ) := by
        have h0 : (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) = ∑ ℓ : Fin P.lSig, log2 (f ℓ.1) :=
          Finset.sum_congr rfl (fun ℓ _ => congrArg log2 (hZ_eq ℓ))
        exact h0.trans (Fin.sum_univ_eq_sum_range (fun ℓ => log2 (f ℓ)) P.lSig)
      have hp : (∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ) = ∏ ℓ ∈ Finset.range P.lSig, f ℓ := by
        have h0 : (∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ) = ∏ ℓ : Fin P.lSig, f ℓ.1 :=
          Finset.prod_congr rfl (fun ℓ _ => hZ_eq ℓ)
        exact h0.trans (Fin.prod_univ_eq_prod_range f P.lSig)
      rw [hs, hp, hlog_prod P.lSig f hf]
    rw [hsum_log, hprod_eq]
    have hZ_pos_R : (0 : ℝ) < (P.Z_num : ℝ) := by
      exact_mod_cast lt_trans (by positivity) P.Z_num_bounds.1
    have hSa_pos : (0 : ℝ) < ((2 ^ P.Sa : ℕ) : ℝ) := by positivity
    unfold log2
    rw [Real.log_div hZ_pos_R.ne' hSa_pos.ne', sub_div]
    congr 1
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    have h2ne : Real.log 2 ≠ 0 := log_two_pos.ne'
    have hlog2_eq : Real.log (2 : ℕ) / Real.log 2 = 1 := by
      rw [Nat.cast_ofNat, div_self h2ne]
    rw [hlog2_eq, mul_one]

noncomputable def gibbsBufCost (P : CompilerParams) (y : Fin P.N_buf) : ℝ :=
  (bufCostQ P y ⟨0, P.N_buf_bounds.1⟩ : ℝ)

noncomputable def gibbsBufZ (P : CompilerParams) : ℝ :=
  ∑ y : Fin P.N_buf, (2 : ℝ) ^ (-gibbsBufCost P y)

noncomputable def gibbsBufProb (P : CompilerParams) (y : Fin P.N_buf) : ℝ :=
  (2 : ℝ) ^ (-gibbsBufCost P y) / gibbsBufZ P

private lemma gibbsBufZ_factor (P : CompilerParams) :
    (∀ y : Fin P.N_buf, gibbsBufCost P y = if y.1 < P.N0 then 0 else (P.H_buf : ℝ)) ∧
    (Finset.univ.filter (fun y : Fin P.N_buf => ¬ y.1 < P.N0)).card = P.N_buf - P.N0 ∧
    34 ≤ P.H_buf ∧
    gibbsBufZ P = (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) * ((2 ^ P.H_buf - 1 : ℕ) : ℝ) ∧
    0 < gibbsBufZ P := by
  have hN := P.N_buf_bounds
  have hN0_lt : P.N0 < P.N_buf := hN.2.1
  have hZ_lt := hN.2.2
  have hb_cost : ∀ y : Fin P.N_buf,
      gibbsBufCost P y = if y.1 < P.N0 then 0 else (P.H_buf : ℝ) := fun y => by
    unfold gibbsBufCost bufCostQ
    have hmod : (y.1 + P.N_buf - 0) % P.N_buf = y.1 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
    simp only [hmod]
    split_ifs <;> simp
  have hc1 : (Finset.univ.filter (fun y : Fin P.N_buf => y.1 < P.N0)).card = P.N0 := by
    refine Eq.trans ?_ (Finset.card_fin P.N0)
    refine Finset.card_nbij'
      (fun y : Fin P.N_buf => if h : y.1 < P.N0 then ⟨y.1, h⟩ else ⟨0, by
        unfold CompilerParams.N0; omega⟩)
      (fun a : Fin P.N0 => ⟨a.1, lt_trans a.2 hN0_lt⟩)
      ?_ ?_ ?_ ?_
    · intro y _
      exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro a _
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
    · intro y hy
      have hy' : y.1 < P.N0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      ext; simp [hy']
    · intro a _
      simp [a.2]
  have hc2 : (Finset.univ.filter (fun y : Fin P.N_buf => ¬ y.1 < P.N0)).card = P.N_buf - P.N0 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P.N_buf)))
      (p := fun y : Fin P.N_buf => y.1 < P.N0)
    rw [Finset.card_univ, Fintype.card_fin, hc1] at htot
    omega
  have hZ_sum : gibbsBufZ P =
      (P.N0 : ℝ) + ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) := by
    unfold gibbsBufZ
    simp_rw [hb_cost]
    have hpart : ∀ y : Fin P.N_buf,
        (2 : ℝ) ^ (-(if y.1 < P.N0 then (0 : ℝ) else (P.H_buf : ℝ))) =
          (if y.1 < P.N0 then 1 else 0) +
          (if ¬ y.1 < P.N0 then (2 : ℝ) ^ (-(P.H_buf : ℝ)) else 0) := by
      intro y; by_cases hy : y.1 < P.N0 <;> simp [hy]
    simp_rw [hpart, Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [Finset.sum_const, hc1, nsmul_eq_mul, mul_one, Finset.sum_const, hc2, nsmul_eq_mul]
  have hH_ge : 34 ≤ P.H_buf := by
    have h1 := P.h_bounds.1
    have h2 : 32 ≤ P.s0 := by unfold CompilerParams.s0; omega
    unfold CompilerParams.H_buf; omega
  have h2H_ge1 : 1 ≤ 2 ^ P.H_buf := Nat.one_le_two_pow
  have hHb : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
    unfold CompilerParams.H_buf; push_cast; rfl
  have hZ_factor : gibbsBufZ P =
      (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) * ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    have hN0_eq : (P.N0 : ℝ) = (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) - (P.Z_num : ℝ) := by
      unfold CompilerParams.N0
      rw [Nat.cast_sub hZ_lt.le, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) (1 + P.Sa + P.s0)]
      push_cast; rfl
    have hNbuf_eq : (P.N_buf : ℝ) =
        (P.Z_num : ℝ) * (((2 : ℝ) ^ (P.H_buf : ℝ)) - 1) := by
      unfold CompilerParams.N_buf
      rw [Nat.cast_mul, Nat.cast_sub h2H_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ← Real.rpow_natCast (2 : ℝ) P.H_buf]
    have hdiff_eq : ((P.N_buf - P.N0 : ℕ) : ℝ) =
        (P.Z_num : ℝ) * (2 : ℝ) ^ (P.H_buf : ℝ) -
          (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) := by
      rw [Nat.cast_sub hN0_lt.le, hNbuf_eq, hN0_eq]; ring
    have hmul_pow : (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) =
        (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two, show (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) + -(P.H_buf : ℝ) =
        1 + (P.Sa : ℝ) - (P.h : ℝ) from by rw [hHb]; ring]
    have hpow_H : (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) * (2 : ℝ) ^ (P.H_buf : ℝ) =
        (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two, show (1 + (P.Sa : ℝ) - (P.h : ℝ)) + (P.H_buf : ℝ) =
        1 + (P.Sa : ℝ) + (P.s0 : ℝ) from by rw [hHb]; ring]
    have hsub_cast : ((2 ^ P.H_buf - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (P.H_buf : ℝ) - 1 := by
      rw [Nat.cast_sub h2H_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ← Real.rpow_natCast (2 : ℝ) P.H_buf]
    rw [hZ_sum, hdiff_eq, hN0_eq, sub_mul, mul_assoc, ← Real.rpow_add zero_lt_two,
      add_neg_cancel, Real.rpow_zero, mul_one, hmul_pow, hsub_cast, mul_sub, mul_one, hpow_H]
    ring
  have hZ_pos : 0 < gibbsBufZ P := by
    rw [hZ_factor]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    have h2H_gt1 : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
      have h4 : 4 ≤ 2 ^ P.H_buf := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_ge)
      exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num : 1 < 4) h4)
    exact mul_pos h2pos h2H_gt1
  exact ⟨hb_cost, hc2, hH_ge, hZ_factor, hZ_pos⟩

lemma permTest_gibbs_buf_prop (P : CompilerParams) :
    IsProbDist (gibbsBufProb P) ∧ (∀ y, 0 < gibbsBufProb P y) ∧
    (∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y) < 1 ∧
    log2 (gibbsBufZ P) = (1 + (P.Sa : ℝ) - (P.h : ℝ)) + log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
  obtain ⟨hb_cost, hc2, hH_ge, hZ_factor, hZ_pos⟩ := gibbsBufZ_factor P
  have h2H_ge1 : 1 ≤ 2 ^ P.H_buf := Nat.one_le_two_pow
  have hHb : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
    unfold CompilerParams.H_buf; push_cast; rfl
  refine ⟨⟨fun y => div_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le hZ_pos.le, by
      dsimp [gibbsBufProb]; rw [← finset_sum_div]; exact div_self hZ_pos.ne'⟩,
    fun y => div_pos (Real.rpow_pos_of_pos zero_lt_two _) hZ_pos, ?_, ?_⟩
  · have hsum_cost : (∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y) =
        ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) * (P.H_buf : ℝ) / gibbsBufZ P := by
      unfold gibbsBufProb
      simp_rw [hb_cost]
      have hpart : ∀ y : Fin P.N_buf,
          (2 : ℝ) ^ (-(if y.1 < P.N0 then (0 : ℝ) else (P.H_buf : ℝ))) / gibbsBufZ P *
            (if y.1 < P.N0 then (0 : ℝ) else (P.H_buf : ℝ)) =
          if ¬ y.1 < P.N0 then (2 : ℝ) ^ (-(P.H_buf : ℝ)) * (P.H_buf : ℝ) / gibbsBufZ P else 0 := by
        intro y
        by_cases hy : y.1 < P.N0
        · simp [hy]
        · simp only [hy, ↓reduceIte, not_false_eq_true]
          ring
      simp_rw [hpart, ← Finset.sum_filter, Finset.sum_const, hc2, nsmul_eq_mul]
      ring
    rw [hsum_cost, div_lt_one hZ_pos]
    have hnum_lt : ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) <
        (2 : ℝ) ^ (1 + (P.Sa : ℝ)) := by
      have hNbuf_eq : (P.N_buf : ℝ) =
          (P.Z_num : ℝ) * (((2 : ℝ) ^ (P.H_buf : ℝ)) - 1) := by
        unfold CompilerParams.N_buf
        rw [Nat.cast_mul, Nat.cast_sub h2H_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          ← Real.rpow_natCast (2 : ℝ) P.H_buf]
      have hdiff_le : ((P.N_buf - P.N0 : ℕ) : ℝ) ≤ (P.N_buf : ℝ) := by
        exact_mod_cast Nat.sub_le P.N_buf P.N0
      have hle_Z : ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) ≤ (P.Z_num : ℝ) := by
        calc
          ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ))
              ≤ (P.Z_num : ℝ) * (((2 : ℝ) ^ (P.H_buf : ℝ)) - 1) *
                (2 : ℝ) ^ (-(P.H_buf : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos zero_lt_two _).le
                linarith
          _ = (P.Z_num : ℝ) * (1 - (2 : ℝ) ^ (-(P.H_buf : ℝ))) := by
                rw [mul_assoc, sub_mul, one_mul, ← Real.rpow_add zero_lt_two, add_neg_cancel,
                  Real.rpow_zero]
          _ ≤ (P.Z_num : ℝ) := by
                refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
                have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(P.H_buf : ℝ)) :=
                  Real.rpow_pos_of_pos zero_lt_two _
                linarith
      have hZ_ltR : (P.Z_num : ℝ) < (2 : ℝ) ^ (1 + (P.Sa : ℝ)) := by
        have h1 : (P.Z_num : ℝ) < ((2 ^ (1 + P.Sa) : ℕ) : ℝ) := by
          exact_mod_cast P.Z_num_bounds.2
        rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (1 + P.Sa), Nat.cast_add,
          Nat.cast_one] at h1
      exact lt_of_le_of_lt hle_Z hZ_ltR
    have hZ_ge : (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) ≤ gibbsBufZ P := by
      rw [hZ_factor]
      have h2H_half : (2 : ℝ) ^ ((P.H_buf : ℝ) - 1) ≤ ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
        have h1 : 2 ^ (P.H_buf - 1) + 1 ≤ 2 ^ P.H_buf := by
          have hp : 2 ^ P.H_buf = 2 * 2 ^ (P.H_buf - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ P.H_buf)]
          have hp1 : 1 ≤ 2 ^ (P.H_buf - 1) := Nat.one_le_two_pow
          omega
        have h1R : ((2 ^ (P.H_buf - 1) : ℕ) : ℝ) ≤ ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_sub_of_add_le h1
        rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (P.H_buf - 1),
          Nat.cast_sub (by omega : 1 ≤ P.H_buf), Nat.cast_one] at h1R
      have hmul_half : (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) =
          (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) * (2 : ℝ) ^ ((P.H_buf : ℝ) - 1) := by
        rw [← Real.rpow_add zero_lt_two, show (1 + (P.Sa : ℝ) - (P.h : ℝ)) + ((P.H_buf : ℝ) - 1) =
          (P.Sa : ℝ) + (P.s0 : ℝ) from by rw [hHb]; ring]
      rw [hmul_half]
      exact mul_le_mul_of_nonneg_left h2H_half (Real.rpow_pos_of_pos zero_lt_two _).le
    have hHb_lt : 2 * (P.H_buf : ℝ) < (2 : ℝ) ^ (P.s0 : ℝ) := by
      have hb : 2 * (P.h + P.s0) < 2 ^ P.s0 := P.h_bounds.2.2
      have hbR : (2 * (P.h + P.s0) : ℝ) < ((2 ^ P.s0 : ℕ) : ℝ) := by exact_mod_cast hb
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) P.s0] at hbR
      linarith
    have hH_nn : (0 : ℝ) ≤ (P.H_buf : ℝ) := Nat.cast_nonneg _
    have hmul_lt : ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) * (P.H_buf : ℝ) ≤
        (2 : ℝ) ^ (1 + (P.Sa : ℝ)) * (P.H_buf : ℝ) :=
      mul_le_mul_of_nonneg_right hnum_lt.le hH_nn
    have hsplit_2 : (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) =
        (2 : ℝ) ^ (P.Sa : ℝ) * (2 : ℝ) ^ (P.s0 : ℝ) := Real.rpow_add zero_lt_two _ _
    have hsplit_1 : (2 : ℝ) ^ (1 + (P.Sa : ℝ)) = 2 * (2 : ℝ) ^ (P.Sa : ℝ) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have hSa_pos : (0 : ℝ) < (2 : ℝ) ^ (P.Sa : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hfin_lt : (2 : ℝ) ^ (1 + (P.Sa : ℝ)) * (P.H_buf : ℝ) <
        (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) := by
      rw [hsplit_1, hsplit_2]
      calc
        2 * (2 : ℝ) ^ (P.Sa : ℝ) * (P.H_buf : ℝ) = (2 : ℝ) ^ (P.Sa : ℝ) * (2 * (P.H_buf : ℝ)) := by
          ring
        _ < (2 : ℝ) ^ (P.Sa : ℝ) * (2 : ℝ) ^ (P.s0 : ℝ) := mul_lt_mul_of_pos_left hHb_lt hSa_pos
    exact lt_of_le_of_lt hmul_lt (lt_of_lt_of_le hfin_lt hZ_ge)
  · rw [hZ_factor]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    have h2H_gt1 : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
      have h4 : 4 ≤ 2 ^ P.H_buf := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_ge)
      exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num : 1 < 4) h4)
    unfold log2
    rw [Real.log_mul h2pos.ne' h2H_gt1.ne', add_div, Real.log_rpow zero_lt_two,
      mul_div_cancel_right₀ _ log_two_pos.ne']

private lemma filter_card_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    @Finset.card α (@Finset.filter α p d1 s) = @Finset.card α (@Finset.filter α p d2 s) := by
  congr 1; ext x; simp only [Finset.mem_filter]

private lemma card_filter_pi {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] (p : ∀ a, β a → Prop)
    [dAll : DecidablePred (fun f : (a : α) → β a => ∀ a, p a (f a))]
    [dOne : ∀ a, DecidablePred (fun y : β a => p a y)] :
    (@Finset.filter ((a : α) → β a) (fun f => ∀ a, p a (f a)) dAll Finset.univ).card =
      ∏ a : α, (@Finset.filter (β a) (fun y => p a y) (dOne a) Finset.univ).card := by
  classical
  have h_all : (@Finset.filter ((a : α) → β a) (fun f => ∀ a, p a (f a)) dAll Finset.univ).card =
      (@Finset.filter ((a : α) → β a) (fun f => ∀ a, p a (f a))
        (Classical.decPred _) Finset.univ).card :=
    filter_card_congr_dec _ _ _ _
  rw [h_all]
  have h1 : (Finset.univ.filter (fun f : (a : α) → β a => ∀ a, p a (f a))).card =
      Fintype.card {f : (a : α) → β a // ∀ a, p a (f a)} :=
    (Fintype.card_subtype _).symm
  have h2 : Fintype.card {f : (a : α) → β a // ∀ a, p a (f a)} =
      Fintype.card ((a : α) → {y : β a // p a y}) :=
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := p))
  have h3 : Fintype.card ((a : α) → {y : β a // p a y}) =
      ∏ a : α, Fintype.card {y : β a // p a y} := Fintype.card_pi
  rw [h1, h2, h3]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [Fintype.card_subtype]
  exact filter_card_congr_dec _ _ _ _

private def permTest_coordEquiv (k : ℕ+) {M_size : ℕ} (hM : 0 < M_size) (k₂ : ℕ) :
    (Fin k.1 × Fin M_size) ⊕ Fin k₂ ≃ Fin (k.1 * M_size + k₂) where
  toFun
    | Sum.inl uv => ⟨uv.1.1 * M_size + uv.2.1, by
        calc
          uv.1.1 * M_size + uv.2.1 < uv.1.1 * M_size + M_size := Nat.add_lt_add_left uv.2.2 _
          _ = (uv.1.1 + 1) * M_size := by ring
          _ ≤ k.1 * M_size := Nat.mul_le_mul_right _ uv.1.2
          _ ≤ k.1 * M_size + k₂ := Nat.le_add_right _ _⟩
    | Sum.inr t => ⟨k.1 * M_size + t.1, by have ht := t.2; omega⟩
  invFun pos :=
    if h : pos.1 < k.1 * M_size then
      Sum.inl (⟨pos.1 / M_size, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩,
        ⟨pos.1 % M_size, Nat.mod_lt _ hM⟩)
    else Sum.inr ⟨pos.1 - k.1 * M_size, by have hpos := pos.2; omega⟩
  left_inv
    | Sum.inl uv => by
      have hlt : uv.1.1 * M_size + uv.2.1 < k.1 * M_size := by
        calc
          _ < uv.1.1 * M_size + M_size := Nat.add_lt_add_left uv.2.2 _
          _ = (uv.1.1 + 1) * M_size := by ring
          _ ≤ k.1 * M_size := Nat.mul_le_mul_right _ uv.1.2
      simp only [hlt, ↓reduceDIte]
      congr 1; ext <;> dsimp only
      · exact nat_mul_add_div_self _ _ _ hM uv.2.2
      · exact nat_mul_add_mod_self _ _ _ uv.2.2
    | Sum.inr t => by
      have hge : ¬ k.1 * M_size + t.1 < k.1 * M_size := by omega
      simp [hge]
  right_inv pos := by
    by_cases h : pos.1 < k.1 * M_size
    · simp only [h, ↓reduceDIte]; ext; exact Nat.div_add_mod' pos.1 M_size
    · simp only [h, ↓reduceDIte]; ext; dsimp only; omega

private def permTest_xEquiv (P : CompilerParams) (L : LossTable) (hX : L.X = P.M) :
    Fin L.X ≃ (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag × Fin P.N_buf where
  toFun x :=
    let hN_pos := P.N_buf_bounds.1
    let m : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
      (lt_of_lt_of_eq x.2 hX) (Nat.mul_comm _ _))⟩
    let y : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
    (mainRaw P m.1, mainSig P m.1, mainTag P m.1, y)
  invFun rst :=
    let m := mainIdxEncode P rst.1 rst.2.1 rst.2.2.1
    ⟨m.1 * P.N_buf + rst.2.2.2.1, by
      rw [hX]
      change m.1 * P.N_buf + rst.2.2.2.1 < P.M0 * P.N_buf
      calc
        m.1 * P.N_buf + rst.2.2.2.1 < m.1 * P.N_buf + P.N_buf :=
          Nat.add_lt_add_left rst.2.2.2.2 _
        _ = (m.1 + 1) * P.N_buf := by ring
        _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
  left_inv x := by
    dsimp only
    have hm_eq : mainIdxEncode P (mainRaw P (x.1 / P.N_buf)) (mainSig P (x.1 / P.N_buf))
        (mainTag P (x.1 / P.N_buf)) =
        ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
          (lt_of_lt_of_eq x.2 hX) (Nat.mul_comm _ _))⟩ :=
      mainIdxEncode_eta P ⟨x.1 / P.N_buf, _⟩
    ext
    dsimp only
    rw [congrArg Fin.val hm_eq]
    exact Nat.div_add_mod' x.1 P.N_buf
  right_inv rst := by
    have hN_pos := P.N_buf_bounds.1
    dsimp only
    have hdiv : ((mainIdxEncode P rst.1 rst.2.1 rst.2.2.1).1 * P.N_buf + rst.2.2.2.1) /
        P.N_buf = (mainIdxEncode P rst.1 rst.2.1 rst.2.2.1).1 := by
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
        Nat.div_eq_of_lt rst.2.2.2.2, zero_add]
    have hmod : ((mainIdxEncode P rst.1 rst.2.1 rst.2.2.1).1 * P.N_buf + rst.2.2.2.1) %
        P.N_buf = rst.2.2.2.1 := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rst.2.2.2.2]
    rcases rst with ⟨rw1, sg1, tg1, bf1⟩
    dsimp at hdiv hmod ⊢
    rw [hdiv]
    have hmr := mainRaw_mainIdxEncode P rw1 sg1 tg1
    have hms := mainSig_mainIdxEncode P rw1 sg1 tg1
    have hmt := mainTag_mainIdxEncode P rw1 sg1 tg1
    exact Prod.ext (funext hmr) (Prod.ext (funext hms) (Prod.ext hmt (Fin.ext hmod)))

private def permTest_opPerm (T : PermTest) (P : CompilerParams) (M : FinitePermModel T)
    (ℓ : Fin P.lSig) : Equiv.Perm (Fin M.size) :=
  if ℓ.1 < P.lSig - 1 then evalOpName T M (ℓ.1 / 3 + 1) else 1

private def permTest_centerOfRaw (T : PermTest) (P : CompilerParams) (M : FinitePermModel T)
    (k : ℕ+) (jV : Fin M.size → ℕ)
    (rawVec : (Fin k.1 × Fin M.size) → Fin 4 → Fin P.q)
    (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) : Fin P.q :=
  let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  if hℓ : ℓ.1 < P.lSig - 1 then
    rawVec (u, (permTest_opPerm T P M ℓ)⁻¹ v) (sigRawSlot P ℓ)
  else
    ⟨affineMarker P.q (jV v) 0 (rawVec (u, v) 3).1, Nat.mod_lt _ hq_pos⟩

private def permTest_rawOf (P : CompilerParams) (L : LossTable) (hX : L.X = P.M)
    {M_size : ℕ} (hM : 0 < M_size) (k : ℕ+) (k₂ : ℕ)
    (w : Word L.X (k.1 * M_size + k₂)) (uv : Fin k.1 × Fin M_size) : Fin 4 → Fin P.q :=
  (permTest_xEquiv P L hX (w (permTest_coordEquiv k hM k₂ (Sum.inl uv)))).1

private def permTest_sigOf (P : CompilerParams) (L : LossTable) (hX : L.X = P.M)
    {M_size : ℕ} (hM : 0 < M_size) (k : ℕ+) (k₂ : ℕ)
    (w : Word L.X (k.1 * M_size + k₂)) (uv : Fin k.1 × Fin M_size) : Fin P.lSig → Fin P.q :=
  (permTest_xEquiv P L hX (w (permTest_coordEquiv k hM k₂ (Sum.inl uv)))).2.1

private def permTest_bufOf (P : CompilerParams) (L : LossTable) (hX : L.X = P.M)
    {M_size : ℕ} (hM : 0 < M_size) (k : ℕ+) (k₂ : ℕ)
    (w : Word L.X (k.1 * M_size + k₂)) (uv : Fin k.1 × Fin M_size) : Fin P.N_buf :=
  (permTest_xEquiv P L hX (w (permTest_coordEquiv k hM k₂ (Sum.inl uv)))).2.2.2

private def permTest_errOf (T : PermTest) (P : CompilerParams) (L : LossTable) (hX : L.X = P.M)
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (w : Word L.X (k.1 * M.size + k₂)) (v : Fin M.size) (ℓ : Fin P.lSig)
    (u : Fin k.1) : Fin P.q :=
  permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ -
    permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ

private def permTest_fullEquiv (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ) :
    Word L.X (k.1 * M.size + k₂) ≃
      ((Fin k.1 × Fin M.size) → Fin 4 → Fin P.q) ×
      ((Fin k.1 × Fin M.size) → Fin P.T_tag) ×
      ((Fin M.size × Fin P.lSig) → (Fin k.1 → Fin P.q)) ×
      (Fin M.size → (Fin k.1 → Fin P.N_buf)) ×
      (Fin k₂ → Fin L.X) where
  toFun w :=
    (permTest_rawOf P L hX M.hSize k k₂ w,
      fun uv => (permTest_xEquiv P L hX (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl uv)))).2.2.1,
      fun vℓ => permTest_errOf T P L hX M k k₂ jV w vℓ.1 vℓ.2,
      fun v u => permTest_bufOf P L hX M.hSize k k₂ w (u, v),
      fun t => w (permTest_coordEquiv k M.hSize k₂ (Sum.inr t)))
  invFun data pos :=
    match (permTest_coordEquiv k M.hSize k₂).symm pos with
    | Sum.inl uv => (permTest_xEquiv P L hX).symm (data.1 uv,
        fun ℓ => permTest_centerOfRaw T P M k jV data.1 uv.1 uv.2 ℓ + data.2.2.1 (uv.2, ℓ) uv.1,
        data.2.1 uv, data.2.2.2.1 uv.2 uv.1)
    | Sum.inr t => data.2.2.2.2 t
  left_inv w := by
    ext1 pos
    dsimp only
    cases hsp : (permTest_coordEquiv k M.hSize k₂).symm pos with
    | inl uv =>
      dsimp only [permTest_errOf]
      have hmid : (fun ℓ => permTest_centerOfRaw T P M k jV
            (permTest_rawOf P L hX M.hSize k k₂ w) uv.1 uv.2 ℓ +
          (permTest_sigOf P L hX M.hSize k k₂ w (uv.1, uv.2) ℓ -
            permTest_centerOfRaw T P M k jV
              (permTest_rawOf P L hX M.hSize k k₂ w) uv.1 uv.2 ℓ)) =
          permTest_sigOf P L hX M.hSize k k₂ w (uv.1, uv.2) := by
        funext ℓ; exact fin_add_sub_cancel_self _ _
      have htuple : (permTest_rawOf P L hX M.hSize k k₂ w uv,
          fun ℓ => permTest_centerOfRaw T P M k jV
            (permTest_rawOf P L hX M.hSize k k₂ w) uv.1 uv.2 ℓ +
            (permTest_sigOf P L hX M.hSize k k₂ w (uv.1, uv.2) ℓ -
              permTest_centerOfRaw T P M k jV
                (permTest_rawOf P L hX M.hSize k k₂ w) uv.1 uv.2 ℓ),
          (permTest_xEquiv P L hX (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl uv)))).2.2.1,
          permTest_bufOf P L hX M.hSize k k₂ w (uv.1, uv.2)) =
          permTest_xEquiv P L hX (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl uv))) :=
        Prod.ext rfl (Prod.ext hmid (Prod.ext rfl rfl))
      have hpos : permTest_coordEquiv k M.hSize k₂ (Sum.inl uv) = pos := by
        rw [← hsp]; exact (permTest_coordEquiv k M.hSize k₂).apply_symm_apply pos
      calc
        (permTest_xEquiv P L hX).symm _ = (permTest_xEquiv P L hX).symm
            (permTest_xEquiv P L hX (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl uv)))) :=
          congrArg (permTest_xEquiv P L hX).symm htuple
        _ = w (permTest_coordEquiv k M.hSize k₂ (Sum.inl uv)) :=
          (permTest_xEquiv P L hX).symm_apply_apply _
        _ = w pos := congrArg w hpos
    | inr t =>
      dsimp only
      have hpos : permTest_coordEquiv k M.hSize k₂ (Sum.inr t) = pos := by
        rw [← hsp]; exact (permTest_coordEquiv k M.hSize k₂).apply_symm_apply pos
      rw [hpos]
  right_inv data := by
    let coordEquiv := permTest_coordEquiv k M.hSize k₂
    let xEquiv := permTest_xEquiv P L hX
    rcases data with ⟨rwV, tgV, errV, bfV, tlV⟩
    have hraw : permTest_rawOf P L hX M.hSize k k₂ (fun pos => match coordEquiv.symm pos with
        | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ =>
            permTest_centerOfRaw T P M k jV rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1,
            tgV uv, bfV uv.2 uv.1)
        | Sum.inr t => tlV t) = rwV := by
      ext1 uv; dsimp only [permTest_rawOf]
      rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
    have hsig : ∀ uv ℓ, permTest_sigOf P L hX M.hSize k k₂
        (fun pos => match coordEquiv.symm pos with
        | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ =>
            permTest_centerOfRaw T P M k jV rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1,
            tgV uv, bfV uv.2 uv.1)
        | Sum.inr t => tlV t) uv ℓ =
        permTest_centerOfRaw T P M k jV rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1 := by
      intro uv ℓ; dsimp only [permTest_sigOf]
      rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
    have htg : (fun uv => (xEquiv ((fun pos => match coordEquiv.symm pos with
        | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ =>
            permTest_centerOfRaw T P M k jV rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1,
            tgV uv, bfV uv.2 uv.1)
        | Sum.inr t => tlV t) (coordEquiv (Sum.inl uv)))).2.2.1) = tgV := by
      ext1 uv; dsimp only; rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
    have hbf : (fun v u => permTest_bufOf P L hX M.hSize k k₂
        (fun pos => match coordEquiv.symm pos with
        | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ =>
            permTest_centerOfRaw T P M k jV rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1,
            tgV uv, bfV uv.2 uv.1)
        | Sum.inr t => tlV t) (u, v)) = bfV := by
      ext1 v; ext1 u; dsimp only [permTest_bufOf]
      rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
    have herr : (fun vℓ : Fin M.size × Fin P.lSig => permTest_errOf T P L hX M k k₂ jV
        (fun pos => match coordEquiv.symm pos with
        | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ =>
            permTest_centerOfRaw T P M k jV rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1,
            tgV uv, bfV uv.2 uv.1)
        | Sum.inr t => tlV t) vℓ.1 vℓ.2) = errV := by
      ext1 vℓ; ext1 u; dsimp only [permTest_errOf]
      rw [hraw, hsig (u, vℓ.1) vℓ.2, fin_add_sub_cancel_left]
    have htl : (fun t => (fun pos => match coordEquiv.symm pos with
        | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ =>
            permTest_centerOfRaw T P M k jV rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1,
            tgV uv, bfV uv.2 uv.1)
        | Sum.inr t => tlV t) (coordEquiv (Sum.inr t))) = tlV := by
      ext1 t; dsimp only; rw [coordEquiv.symm_apply_apply]
    ext1
    · exact hraw
    · ext1
      · exact htg
      · ext1
        · exact herr
        · ext1
          · exact hbf
          · exact htl

private lemma method_of_types_card_lb_fin {m n : ℕ} (hn : 0 < n) (c : Fin m → ℕ)
    (hsum : ∑ a : Fin m, c a = n) (t : Fin m → ℝ)
    (ht : ∀ a, t a = (c a : ℝ) / (n : ℝ)) :
    ((n + 1 : ℝ) ^ (-(m : ℝ))) * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t) ≤
      ((Finset.univ.filter (fun u : Fin n → Fin m => ∀ a, wordCount u a = c a)).card :
        ℝ) := by
  have hm := method_of_types_card_lower_bound hn c hsum
  dsimp only at hm
  have hfreq : (fun a : Fin m => (c a : ℝ) / (n : ℝ)) = t := funext (fun a => (ht a).symm)
  rw [hfreq, Fintype.card_fin] at hm
  refine le_trans hm ?_
  exact Nat.cast_le.mpr (le_of_eq (filter_card_congr_dec _ _ _ _))

private lemma type_filter_card_pos_fin {m n : ℕ} (hn : 0 < n) (c : Fin m → ℕ)
    (hsum : ∑ a : Fin m, c a = n) :
    0 < (Finset.univ.filter (fun u : Fin n → Fin m => ∀ a, wordCount u a = c a)).card := by
  have hm := method_of_types_card_lb_fin hn c hsum (fun a => (c a : ℝ) / (n : ℝ)) (fun _ => rfl)
  have hpos : (0 : ℝ) < ((n + 1 : ℝ) ^ (-(m : ℝ))) *
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (fun a => (c a : ℝ) / (n : ℝ))) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos zero_lt_two _)
  exact_mod_cast lt_of_lt_of_le hpos hm

private lemma permTest_B0_card_and_nonempty (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (cSig : Fin P.lSig → Fin P.q → ℕ) (hcSig : ∀ ℓ, ∑ e, cSig ℓ e = k.1)
    (cBuf : Fin P.N_buf → ℕ) (hcBuf : ∑ y, cBuf y = k.1) :
    let B₀ : Finset (Word L.X (k.1 * M.size + k₂)) := Finset.univ.filter (fun w =>
      (∀ v : Fin M.size, ∀ ℓ : Fin P.lSig, ∀ e : Fin P.q,
        wordCount (permTest_errOf T P L hX M k k₂ jV w v ℓ) e = cSig ℓ e) ∧
      (∀ v : Fin M.size, ∀ y : Fin P.N_buf,
        wordCount (fun u : Fin k.1 => permTest_bufOf P L hX M.hSize k k₂ w (u, v)) y = cBuf y))
    B₀.card =
      ((P.q ^ 4 * P.T_tag) ^ (k.1 * M.size)) *
      (∏ ℓ : Fin P.lSig,
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card ^
          M.size) *
      ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card ^ M.size) *
      (L.X ^ k₂) ∧ B₀.Nonempty := by
  intro B₀
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let fullEquiv := permTest_fullEquiv T P L hX M k k₂ jV
  let errSet := Finset.univ.filter
    (fun ef : (Fin M.size × Fin P.lSig) → (Fin k.1 → Fin P.q) =>
      ∀ vℓ : Fin M.size × Fin P.lSig, ∀ e, wordCount (ef vℓ) e = cSig vℓ.2 e)
  let bufSet := Finset.univ.filter
    (fun bf : Fin M.size → (Fin k.1 → Fin P.N_buf) =>
      ∀ v : Fin M.size, ∀ y, wordCount (bf v) y = cBuf y)
  let imgSet : Finset (((Fin k.1 × Fin M.size) → Fin 4 → Fin P.q) ×
      ((Fin k.1 × Fin M.size) → Fin P.T_tag) ×
      ((Fin M.size × Fin P.lSig) → (Fin k.1 → Fin P.q)) ×
      (Fin M.size → (Fin k.1 → Fin P.N_buf)) × (Fin k₂ → Fin L.X)) :=
    Finset.univ ×ˢ Finset.univ ×ˢ errSet ×ˢ bufSet ×ˢ Finset.univ
  have hcard_bij : B₀.card = imgSet.card := by
    refine Finset.card_nbij' fullEquiv fullEquiv.symm ?_ ?_
      (fun w _ => fullEquiv.left_inv w) (fun d _ => fullEquiv.right_inv d)
    · intro w hw
      have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      simp only [Finset.mem_coe, imgSet, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        errSet, bufSet, Finset.mem_filter]
      exact ⟨fun vℓ => hw'.1 vℓ.1 vℓ.2, hw'.2⟩
    · intro d hd
      simp only [Finset.mem_coe, imgSet, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        errSet, bufSet, Finset.mem_filter] at hd
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hback := fullEquiv.right_inv d
      have herr_eq : (fun vℓ : Fin M.size × Fin P.lSig =>
          permTest_errOf T P L hX M k k₂ jV (fullEquiv.symm d) vℓ.1 vℓ.2) = d.2.2.1 :=
        congrArg (fun z => z.2.2.1) hback
      have hbuf_eq : (fun v u => permTest_bufOf P L hX M.hSize k k₂ (fullEquiv.symm d) (u, v)) =
          d.2.2.2.1 :=
        congrArg (fun z => z.2.2.2.1) hback
      refine ⟨fun v ℓ => ?_, fun v => ?_⟩
      · have he := congrFun herr_eq (v, ℓ)
        rw [he]
        exact hd.1 (v, ℓ)
      · have hb := congrFun hbuf_eq v
        rw [hb]
        exact hd.2 v
  have hB₀_card : B₀.card =
      ((P.q ^ 4 * P.T_tag) ^ (k.1 * M.size)) *
      (∏ ℓ : Fin P.lSig,
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card ^
          M.size) *
      ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card ^ M.size) *
      (L.X ^ k₂) := by
    rw [hcard_bij]
    simp only [imgSet, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin]
    have herr_card : errSet.card = ∏ ℓ : Fin P.lSig,
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card ^
          M.size := by
      dsimp only [errSet]
      refine (card_filter_pi (fun (vℓ : Fin M.size × Fin P.lSig) (u : Fin k.1 → Fin P.q) =>
        ∀ e, wordCount u e = cSig vℓ.2 e)).trans ?_
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      refine Finset.prod_congr rfl (fun ℓ _ => ?_)
      calc
        _ = ∏ _v : Fin M.size, (Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
            ∀ e, wordCount u e = cSig ℓ e)).card :=
          Finset.prod_congr rfl (fun _ _ => filter_card_congr_dec _ _ _ _)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbuf_card : bufSet.card =
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card ^ M.size := by
      dsimp only [bufSet]
      refine (card_filter_pi (fun (_ : Fin M.size) (u : Fin k.1 → Fin P.N_buf) =>
        ∀ y, wordCount u y = cBuf y)).trans ?_
      calc
        _ = ∏ _v : Fin M.size, (Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
            ∀ y, wordCount u y = cBuf y)).card :=
          Finset.prod_congr rfl (fun _ _ => filter_card_congr_dec _ _ _ _)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [herr_card, hbuf_card, mul_pow]
    ring
  refine ⟨hB₀_card, ?_⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro hmt
  have hc0 : B₀.card = 0 := by rw [hmt]; simp
  rw [hB₀_card] at hc0
  have hSig_ne : ∀ ℓ, 0 < (Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
      ∀ e, wordCount u e = cSig ℓ e)).card := fun ℓ =>
    type_filter_card_pos_fin k.2 (cSig ℓ) (hcSig ℓ)
  have hBuf_ne : 0 < (Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
      ∀ y, wordCount u y = cBuf y)).card :=
    type_filter_card_pos_fin k.2 cBuf hcBuf
  have hprod_pos : 0 < ∏ ℓ : Fin P.lSig,
      (Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card ^
        M.size := Finset.prod_pos (fun ℓ _ => pow_pos (hSig_ne ℓ) _)
  have hpos_all : 0 < ((P.q ^ 4 * P.T_tag) ^ (k.1 * M.size)) *
      (∏ ℓ : Fin P.lSig, (Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card ^ M.size) *
      ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card ^ M.size) * (L.X ^ k₂) :=
    mul_pos (mul_pos (mul_pos (pow_pos (mul_pos (pow_pos hq_pos _) P.T_tag_pos) _) hprod_pos)
      (pow_pos hBuf_ne _)) (pow_pos L.hX _)
  omega

private lemma sum_univ_ite_eq_const {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (c : ℝ) : (∑ x : α, if a = x then c else 0) = c := by
  rw [Finset.sum_ite_eq' Finset.univ a (fun _ => c)]
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma ite_sum_zero {α : Type*} (s : Finset α) (P : Prop) [Decidable P]
    (f : α → ℝ) : (if P then ∑ a ∈ s, f a else 0) = ∑ a ∈ s, if P then f a else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Finset.sum_const_zero]

private lemma permTest_uvPx_isProbDist (P : CompilerParams) (L : LossTable)
    {M_size : ℕ} (hM : 0 < M_size) (k : ℕ+) (k₂ : ℕ)
    (μ : Word L.X (k.1 * M_size + k₂) → ℝ) (hμ : IsProbDist μ)
    (u : Fin k.1) (v : Fin M_size) :
    IsProbDist (fun x : Fin L.X => ∑ w : Word L.X (k.1 * M_size + k₂),
      if w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v))) = x then μ w else 0) := by
  refine ⟨fun x => Finset.sum_nonneg (fun w _ => by
      split_ifs <;> [exact hμ.1 w; exact le_rfl]), ?_⟩
  rw [Finset.sum_comm]
  calc
    _ = ∑ w : Word L.X (k.1 * M_size + k₂), μ w := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      exact sum_univ_ite_eq_const _ (μ w)
    _ = 1 := hμ.2

private noncomputable def permTest_uvNu (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) (v : Fin M.size)
    (mc : Fin P.M0 × (Fin P.lSig → Fin P.q)) : ℝ :=
  ∑ w : Word L.X (k.1 * M.size + k₂),
    if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
      permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2
    then μ w else 0

private lemma permTest_uvNu_isProbDist (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (hμ : IsProbDist μ)
    (u : Fin k.1) (v : Fin M.size) :
    IsProbDist (permTest_uvNu T P L hX M k k₂ jV μ u v) := by
  refine ⟨fun mc => Finset.sum_nonneg (fun w _ => by
      split_ifs <;> [exact hμ.1 w; exact le_rfl]), ?_⟩
  dsimp only [permTest_uvNu]
  trans ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q), ∑ w : Word L.X (k.1 * M.size + k₂),
      if mc.2 ℓ = x then
        (if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2
        then μ w else 0)
      else 0
  · exact Finset.sum_congr rfl (fun mc _ => ite_sum_zero _ _ _)
  rw [Finset.sum_comm]
  calc
    _ = ∑ w : Word L.X (k.1 * M.size + k₂), μ w := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      let m0 : Fin P.M0 := ⟨(w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (lt_of_lt_of_eq (w _).2 hX) (Nat.mul_comm _ _))⟩
      have heq : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
          ((w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
            permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2) ↔
          mc = (m0, permTest_centerOfRaw T P M k jV
            (permTest_rawOf P L hX M.hSize k k₂ w) u v) := fun mc => by
        constructor
        · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1.symm) h2.symm
        · intro h; subst h; exact ⟨rfl, rfl⟩
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = 1 := hμ.2

private lemma permTest_uvNu_margLeft (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) (v : Fin M.size) :
    margLeft (permTest_uvNu T P L hX M k k₂ jV μ u v) = fun m : Fin P.M0 =>
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1
        then μ w else 0 := by
  ext m
  dsimp only [margLeft, permTest_uvNu]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hm_eq : (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1
  · simp only [hm_eq, ↓reduceIte, true_and]
    exact sum_univ_ite_eq_const _ (μ w)
  · simp only [hm_eq, ↓reduceIte, false_and, Finset.sum_const_zero]

private lemma permTest_uvNu_raw_eq (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) (v : Fin M.size) (s : Fin 4) :
    (fun x : Fin P.q => ∑ m : Fin P.M0,
      if mainRaw P m.1 s = x then margLeft (permTest_uvNu T P L hX M k k₂ jV μ u v) m else 0) =
      fun x : Fin P.q => ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_rawOf P L hX M.hSize k k₂ w (u, v) s = x then μ w else 0 := by
  ext x
  rw [permTest_uvNu_margLeft]
  dsimp only [permTest_rawOf, permTest_xEquiv, Equiv.coe_fn_mk]
  trans ∑ m : Fin P.M0, ∑ w : Word L.X (k.1 * M.size + k₂),
      if mainRaw P m.1 s = x then
        (if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1
          then μ w else 0)
      else 0
  · exact Finset.sum_congr rfl (fun m _ => ite_sum_zero _ _ _)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hlt : (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf < P.M0 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (lt_of_lt_of_eq (w _).2 hX) (Nat.mul_comm _ _))
  by_cases hrx :
      mainRaw P ((w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf) s = x
  · simp only [hrx, ↓reduceIte]
    have hs' : (∑ m : Fin P.M0, if mainRaw P m.1 s = x then
        (if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1
          then μ w else 0) else 0) =
        ∑ m : Fin P.M0,
          if m = ⟨(w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩
          then μ w else 0 := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hm_eq :
          m = ⟨(w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩
      · subst hm_eq; simp only [hrx, ↓reduceIte]
      · have hne : (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf ≠ m.1 :=
          fun h => hm_eq (Fin.ext h.symm)
        simp only [hm_eq, ↓reduceIte, hne, ite_self]
    rw [hs']; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hrx, ↓reduceIte]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    by_cases hm_eq : (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1
    · rw [← hm_eq]; simp only [hrx, ↓reduceIte]
    · simp only [hm_eq, ↓reduceIte, ite_self]

private lemma permTest_uvNu_C_eq (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) :
    (fun x : Fin P.q => ∑ mc, if mc.2 ℓ = x then permTest_uvNu T P L hX M k k₂ jV μ u v mc else 0) =
      fun x : Fin P.q => ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ = x
        then μ w else 0 := by
  ext x
  dsimp only [permTest_uvNu]
  trans ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q), ∑ w : Word L.X (k.1 * M.size + k₂),
      if mc.2 ℓ = x then
        (if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2
        then μ w else 0)
      else 0
  · exact Finset.sum_congr rfl (fun mc _ => ite_sum_zero _ _ _)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hlt : (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf < P.M0 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (lt_of_lt_of_eq (w _).2 hX) (Nat.mul_comm _ _))
  let mc0 : Fin P.M0 × (Fin P.lSig → Fin P.q) :=
    (⟨(w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩,
      permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v)
  have hiff : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
      ((w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
        permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2) ↔
      mc = mc0 := fun mc => by
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1.symm) h2.symm
    · intro h; subst h; exact ⟨rfl, rfl⟩
  by_cases hcx :
      permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ = x
  · simp only [hcx, ↓reduceIte]
    have hs' : (∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
        if mc.2 ℓ = x then
          (if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
            permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2
          then μ w else 0) else 0) =
        ∑ mc, if mc = mc0 then μ w else 0 := by
      refine Finset.sum_congr rfl (fun mc _ => ?_)
      rw [hiff mc]
      by_cases hmc : mc = mc0
      · subst hmc; simp only [mc0, hcx, ↓reduceIte]
      · simp only [hmc, ↓reduceIte, ite_self]
    rw [hs']; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hcx, ↓reduceIte]
    refine Finset.sum_eq_zero (fun mc _ => ?_)
    rw [hiff mc]
    by_cases hmc : mc = mc0
    · subst hmc; simp only [mc0, hcx, ↓reduceIte]
    · simp only [hmc, ↓reduceIte, ite_self]

private lemma permTest_uvNu_pr_eq (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) :
    (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then permTest_uvNu T P L hX M k k₂ jV μ u v mc else 0) =
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
        then μ w else 0 := by
  dsimp only [permTest_uvNu, permTest_sigOf, permTest_xEquiv, Equiv.coe_fn_mk]
  trans ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q), ∑ w : Word L.X (k.1 * M.size + k₂),
      if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then
        (if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2
        then μ w else 0)
      else 0
  · exact Finset.sum_congr rfl (fun mc _ => ite_sum_zero _ _ _)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hlt : (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf < P.M0 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (lt_of_lt_of_eq (w _).2 hX) (Nat.mul_comm _ _))
  let mc0 : Fin P.M0 × (Fin P.lSig → Fin P.q) :=
    (⟨(w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩,
      permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v)
  have hiff : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
      ((w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
        permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2) ↔
      mc = mc0 := fun mc => by
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1.symm) h2.symm
    · intro h; subst h; exact ⟨rfl, rfl⟩
  by_cases hne : mainSig P ((w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf) ℓ ≠
      permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
  · simp only [hne, ↓reduceIte]
    have hs' : (∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
        if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then
          (if (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
            permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = mc.2
          then μ w else 0) else 0) =
        ∑ mc, if mc = mc0 then μ w else 0 := by
      refine Finset.sum_congr rfl (fun mc _ => ?_)
      rw [hiff mc]
      by_cases hmc : mc = mc0
      · subst hmc; simp only [mc0, hne, ↓reduceIte]
      · simp only [hmc, ↓reduceIte, ite_self]
    rw [hs']; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero (fun mc _ => ?_)
    rw [hiff mc]
    by_cases hmc : mc = mc0
    · subst hmc; simp only [mc0, hne, ↓reduceIte]
    · simp only [hmc, ↓reduceIte, ite_self]

private lemma permTest_uvNu_marker (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) (v : Fin M.size) :
    ∀ m c, permTest_uvNu T P L hX M k k₂ jV μ u v (m, c) ≠ 0 →
      (c ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩).1 =
        affineMarker P.q (jV v) 0 (mainRaw P m.1 3).1 := by
  intro m c hmc
  have hex : ∃ w : Word L.X (k.1 * M.size + k₂),
      (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1 ∧
      permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v = c := by
    by_contra hno
    exact hmc (Finset.sum_eq_zero (fun w _ => by
      split_ifs with hc1
      · exfalso; exact hno ⟨w, hc1⟩
      · rfl))
  obtain ⟨w, hwm, hwc⟩ := hex
  rw [← hwc, ← hwm]
  dsimp only [permTest_centerOfRaw, permTest_rawOf, permTest_xEquiv, Equiv.coe_fn_mk]
  have hnot : ¬ P.lSig - 1 < P.lSig - 1 := Nat.lt_irrefl _
  simp only [hnot, ↓reduceDIte]

private lemma permTest_uvPx_main_eq (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) (v : Fin M.size) (m : Fin P.M0) :
    margLeft (permTest_uvNu T P L hX M k k₂ jV μ u v) m =
      ∑ y : Fin P.N_buf, (fun x : Fin L.X => ∑ w : Word L.X (k.1 * M.size + k₂),
        if w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v))) = x then μ w else 0)
        (Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩) := by
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  rw [permTest_uvNu_margLeft, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hm_eq : (∃ y : Fin P.N_buf,
      (Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
        calc
          m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
          _ = (m.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ : Fin L.X) =
      w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))) ↔
      (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1 := by
    constructor
    · rintro ⟨y, hy⟩
      have h1 := congrArg (fun x : Fin L.X => x.1 / P.N_buf) hy
      rw [fin_val_cast_p3b, nat_mul_add_div_self _ _ _ hN_pos y.2] at h1
      exact h1.symm
    · intro hd
      refine ⟨⟨(w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 % P.N_buf,
        Nat.mod_lt _ hN_pos⟩, ?_⟩
      ext; rw [fin_val_cast_p3b]; dsimp only; rw [← hd]; exact Nat.div_add_mod' _ P.N_buf
  by_cases hd : (w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1
  · simp only [hd, ↓reduceIte]
    obtain ⟨y0, hy0⟩ := hm_eq.mpr hd
    have hs' : (∑ y : Fin P.N_buf, if w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v))) =
        Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ w else 0) =
        ∑ y : Fin P.N_buf, if y = y0 then μ w else 0 := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : y = y0
      · subst hy; simp only [hy0, ↓reduceIte]
      · have hne : w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v))) ≠
            Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
              calc
                m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                _ = (m.1 + 1) * P.N_buf := by ring
                _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
          intro heq
          have h2 := hy0.trans heq
          have hmod := congrArg (fun z : Fin L.X => z.1 % P.N_buf) h2
          rw [fin_val_cast_p3b, fin_val_cast_p3b, nat_mul_add_mod_self _ _ _ y0.2,
            nat_mul_add_mod_self _ _ _ y.2] at hmod
          exact hy (Fin.ext hmod.symm)
        simp only [hy, ↓reduceIte, hne]
    rw [hs']; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have hne : w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v))) ≠
        Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ :=
      fun heq => hd (hm_eq.mp ⟨y, heq.symm⟩)
    simp only [hne, ↓reduceIte]

private lemma permTest_uvPx_buf_eq (P : CompilerParams) (L : LossTable)
    {M_size : ℕ} (hM : 0 < M_size) (hX : L.X = P.M) (k : ℕ+) (k₂ : ℕ)
    (μ : Word L.X (k.1 * M_size + k₂) → ℝ) (u : Fin k.1) (v : Fin M_size) (y : Fin P.N_buf) :
    (∑ w : Word L.X (k.1 * M_size + k₂),
      if permTest_bufOf P L hX hM k k₂ w (u, v) = y then μ w else 0) =
      ∑ m : Fin P.M0, (fun x : Fin L.X => ∑ w : Word L.X (k.1 * M_size + k₂),
        if w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v))) = x then μ w else 0)
        (Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩) := by
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  dsimp only [permTest_bufOf, permTest_xEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hm_eq : ∀ m : Fin P.M0, (w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v))) =
      Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
        calc
          m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
          _ = (m.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩) ↔
      ((w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v)))).1 % P.N_buf = y.1 ∧
        (w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v)))).1 / P.N_buf = m.1) := fun m => by
    constructor
    · intro heq
      have h1 := congrArg Fin.val heq
      rw [h1, fin_val_cast_p3b]
      exact ⟨nat_mul_add_mod_self _ _ _ y.2, nat_mul_add_div_self _ _ _ hN_pos y.2⟩
    · rintro ⟨hm1, hm2⟩; ext; rw [fin_val_cast_p3b]; dsimp only; rw [← hm1, ← hm2]
      exact Nat.div_add_mod' _ P.N_buf
  by_cases hwy : (w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v)))).1 % P.N_buf = y.1
  · have hwy_fin : (⟨(w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v)))).1 % P.N_buf,
        Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = y := Fin.ext hwy
    simp only [hwy_fin, ↓reduceIte]
    let m0 : Fin P.M0 := ⟨(w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v)))).1 / P.N_buf,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (lt_of_lt_of_eq (w _).2 hX) (Nat.mul_comm _ _))⟩
    have hs' : (∑ m : Fin P.M0, if w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v))) =
        Fin.cast hX.symm ⟨m.1 * P.N_buf + y.1, by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ w else 0) =
        ∑ m : Fin P.M0, if m = m0 then μ w else 0 := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [hm_eq m]
      by_cases hm1 : m = m0
      · subst hm1; simp only [m0, hwy, ↓reduceIte, true_and]
      · have hne : (w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v)))).1 / P.N_buf ≠ m.1 :=
          fun h => hm1 (Fin.ext h.symm)
        simp only [hm1, ↓reduceIte, hne, and_false]
    rw [hs']; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hwy_fin : (⟨(w (permTest_coordEquiv k hM k₂ (Sum.inl (u, v)))).1 % P.N_buf,
        Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) ≠ y := fun h => hwy (congrArg Fin.val h)
    simp only [hwy_fin, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun m _ => ?_)
    rw [hm_eq m]; simp only [hwy, false_and, ↓reduceIte]

private lemma permTest_one_coord_dom_sup (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (j0 : ℕ) (hj0 : j0 < 9 ^ P.mWords)
    (ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hν : IsProbDist ν)
    (hmarker : ∀ m c, ν (m, c) ≠ 0 →
      (c ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩).1 =
        affineMarker P.q j0 0 (mainRaw P m.1 3).1)
    (pRaw : Fin 4 → Fin P.q → ℝ)
    (hpRaw : ∀ s, (fun x => ∑ m : Fin P.M0,
      if mainRaw P m.1 s = x then margLeft ν m else 0) = pRaw s)
    (pC : Fin P.lSig → Fin P.q → ℝ)
    (hpC : ∀ ℓ, (fun x => ∑ mc, if mc.2 ℓ = x then ν mc else 0) = pC ℓ)
    (pr : Fin P.lSig → ℝ)
    (hpr : ∀ ℓ, (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0) = pr ℓ) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    Finset.univ.sup' (fin_univ_nonempty (by
      have hM0_pos : 0 < P.M0 := by
        unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
      exact Nat.add_pos_left (Nat.mul_pos hM0_pos hM0_pos) (P.M0 ^ P.q) :
      0 < P.M0 * P.M0 + P.M0 ^ P.q)) (fun qIdx => mainBayesLoss T P qIdx (margLeft ν)) ≤
      (P.B : ℝ) +
      ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        (pr ℓ + V_R hq_pos (pC ℓ) - V_R hq_pos (pRaw (sigRawSlot P ℓ))) +
      (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
        (fun i => F_R (pRaw ⟨i.1, by omega⟩))
        (fun ℓ => F_R (pC ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) := by
  intro hq_pos
  refine Finset.sup'_le _ _ (fun qIdx _ => ?_)
  have hdom := one_coord_domination_3_1 T P hm hn hr j0 0 hj0 ν hν hmarker qIdx
  simp_rw [hpRaw, hpC, hpr] at hdom
  exact hdom

private lemma permTest_uv_bound_core (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (hX : L.X = P.M) (hQ : L.Q = P.M0 * P.M0 + P.M0 ^ P.q) (hA : L.A = 2 * (P.q * P.N_buf))
    (hc : ∀ x q a, L.c x q a = permTestToLossTable_c T P
      (Fin.cast hX x) (Fin.cast hQ q) (Fin.cast hA a))
    (j0 : ℕ) (hj0 : j0 < 9 ^ P.mWords)
    (px : Fin L.X → ℝ) (ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ)
    (pRaw : Fin 4 → Fin P.q → ℝ) (pBuf : Fin P.N_buf → ℝ)
    (pC : Fin P.lSig → Fin P.q → ℝ) (pr : Fin P.lSig → ℝ)
    (hν : IsProbDist ν)
    (hmarker : ∀ m c, ν (m, c) ≠ 0 →
      (c ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩).1 =
        affineMarker P.q j0 0 (mainRaw P m.1 3).1)
    (hp_main : ∀ m : Fin P.M0, margLeft ν m = ∑ y : Fin P.N_buf, px (Fin.cast hX.symm ⟨
      m.1 * P.N_buf + y.1, by
        calc
          m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
          _ = (m.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩))
    (hp_buf : ∀ y : Fin P.N_buf, pBuf y = ∑ m : Fin P.M0, px (Fin.cast hX.symm ⟨
      m.1 * P.N_buf + y.1, by
        calc
          m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
          _ = (m.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩))
    (hpRaw : ∀ s, (fun x => ∑ m : Fin P.M0,
      if mainRaw P m.1 s = x then margLeft ν m else 0) = pRaw s)
    (hpC : ∀ ℓ, (fun x => ∑ mc, if mc.2 ℓ = x then ν mc else 0) = pC ℓ)
    (hpr : ∀ ℓ, (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0) = pr ℓ) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    g L px ≤
      ((P.B : ℝ) +
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (pr ℓ + V_R hq_pos (pC ℓ) - V_R hq_pos (pRaw (sigRawSlot P ℓ))) +
        (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
          (fun i => F_R (pRaw ⟨i.1, by omega⟩))
          (fun ℓ => F_R (pC ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
        ∑ y : Fin P.N_buf, pBuf y * gibbsBufCost P y) / (P.denom : ℝ) := by
  intro hq_pos
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  let b0 : Fin P.N_buf := ⟨0, hN_pos⟩
  have hg_split := permTest_g_le_main_add_buf_aux T P L hX hQ hA hc px
    (margLeft ν) hp_main pBuf hp_buf b0
  have hsup_le := permTest_one_coord_dom_sup T P hm hn hr j0 hj0 ν hν hmarker
    pRaw hpRaw pC hpC pr hpr
  have hbuf_eq : (∑ y : Fin P.N_buf, pBuf y * (bufCostQ P y b0 : ℝ)) =
      ∑ y : Fin P.N_buf, pBuf y * gibbsBufCost P y := rfl
  rw [hbuf_eq] at hg_split
  exact le_trans hg_split (div_le_div_of_nonneg_right (add_le_add_right hsup_le _) hden_pos.le)

private lemma permTest_uv_bound (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (hX : L.X = P.M) (hQ : L.Q = P.M0 * P.M0 + P.M0 ^ P.q) (hA : L.A = 2 * (P.q * P.N_buf))
    (hc : ∀ x q a, L.c x q a = permTestToLossTable_c T P
      (Fin.cast hX x) (Fin.cast hQ q) (Fin.cast hA a))
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (hjV_lt : ∀ v, jV v < 9 ^ P.mWords)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (hμ : IsProbDist μ)
    (u : Fin k.1) (v : Fin M.size) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let pRawUV (s : Fin 4) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_rawOf P L hX M.hSize k k₂ w (u, v) s = x then μ w else 0
    let pBufUV (y : Fin P.N_buf) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_bufOf P L hX M.hSize k k₂ w (u, v) = y then μ w else 0
    let pCUV (ℓ : Fin P.lSig) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ = x
        then μ w else 0
    let prUV (ℓ : Fin P.lSig) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
        then μ w else 0
    g L (fun x => ∑ w : Word L.X (k.1 * M.size + k₂),
        if w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v))) = x then μ w else 0) ≤
      ((P.B : ℝ) +
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (prUV ℓ + V_R hq_pos (pCUV ℓ) - V_R hq_pos (pRawUV (sigRawSlot P ℓ))) +
        (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
          (fun i => F_R (pRawUV ⟨i.1, by omega⟩))
          (fun ℓ => F_R (pCUV ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
        ∑ y : Fin P.N_buf, pBufUV y * gibbsBufCost P y) / (P.denom : ℝ) := by
  intro _hq_pos pRawUV pBufUV pCUV prUV
  exact permTest_uv_bound_core T P L hm hn hr hX hQ hA hc (jV v) (hjV_lt v)
    (fun x : Fin L.X => ∑ w : Word L.X (k.1 * M.size + k₂),
      if w (permTest_coordEquiv k M.hSize k₂ (Sum.inl (u, v))) = x then μ w else 0)
    (permTest_uvNu T P L hX M k k₂ jV μ u v) pRawUV pBufUV pCUV prUV
    (permTest_uvNu_isProbDist T P L hX M k k₂ jV μ hμ u v)
    (permTest_uvNu_marker T P L hX M k k₂ jV μ u v)
    (permTest_uvPx_main_eq T P L hX M k k₂ jV μ u v)
    (permTest_uvPx_buf_eq P L M.hSize hX k k₂ μ u v)
    (permTest_uvNu_raw_eq T P L hX M k k₂ jV μ u v)
    (permTest_uvNu_C_eq T P L hX M k k₂ jV μ u v)
    (permTest_uvNu_pr_eq T P L hX M k k₂ jV μ u v)

private lemma permTest_V_sum_zero (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hX : L.X = P.M) (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let pRawUV (v : Fin M.size) (s : Fin 4) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_rawOf P L hX M.hSize k k₂ w (u, v) s = x then μ w else 0
    let pCUV (v : Fin M.size) (ℓ : Fin P.lSig) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ = x
        then μ w else 0
    ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      (V_R hq_pos (pCUV v ℓ) - V_R hq_pos (pRawUV v (sigRawSlot P ℓ))) = 0 := by
  intro hq_pos pRawUV pCUV
  let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
  have hpC_shift : ∀ (v : Fin M.size) (ℓ : Fin P.lSig), ℓ.1 < P.lSig - 1 →
      pCUV v ℓ = pRawUV ((permTest_opPerm T P M ℓ)⁻¹ v) (sigRawSlot P ℓ) := by
    intro v ℓ hℓ; ext x
    dsimp [pCUV, pRawUV, permTest_centerOfRaw]
    simp [hℓ]
  have hVm_zero : ∀ v : Fin M.size,
      V_R hq_pos (pCUV v mIdx) = V_R hq_pos (pRawUV v (sigRawSlot P mIdx)) := by
    intro v
    let aff : Equiv.Perm (Fin P.q) :=
      have hk : P.q = 2 ^ P.kPow := rfl
      have hbij0 := affineMarker_bijective_pow2 P.kPow (jV v) 0
      Equiv.ofBijective (fun t : Fin P.q => ⟨affineMarker P.q (jV v) 0 t.1, Nat.mod_lt _ hq_pos⟩)
        (Finite.injective_iff_bijective.mp (fun t1 t2 heq => by
          let t1' : Fin (2 ^ P.kPow) := Fin.cast hk t1
          let t2' : Fin (2 ^ P.kPow) := Fin.cast hk t2
          have ht1 : t1'.1 = t1.1 := fin_val_cast_p3b hk t1
          have ht2 : t2'.1 = t2.1 := fin_val_cast_p3b hk t2
          have h1 : (⟨affineMarker (2 ^ P.kPow) (jV v) 0 t1'.1,
              Nat.mod_lt _ (pow_pos (by norm_num) P.kPow)⟩ : Fin (2 ^ P.kPow)) =
              ⟨affineMarker (2 ^ P.kPow) (jV v) 0 t2'.1,
              Nat.mod_lt _ (pow_pos (by norm_num) P.kPow)⟩ := by
            have heq' : affineMarker P.q (jV v) 0 t1.1 = affineMarker P.q (jV v) 0 t2.1 :=
              congrArg Fin.val heq
            ext; dsimp only; rw [ht1, ht2, ← hk]; exact heq'
          have hinj := congrArg Fin.val (hbij0.injective h1)
          exact Fin.ext (by rw [← ht1, ← ht2]; exact hinj)))
    have hslot : sigRawSlot P mIdx = 3 := by
      have hnot : ¬ mIdx.1 < P.lSig - 1 := by dsimp only [mIdx]; omega
      unfold sigRawSlot; simp only [hnot, ↓reduceDIte]
    rw [hslot]
    have hpush : ∀ x : Fin P.q, pCUV v mIdx (aff x) = pRawUV v 3 x := by
      intro x; dsimp only [pCUV, pRawUV, permTest_centerOfRaw, mIdx]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have hnot : ¬ P.lSig - 1 < P.lSig - 1 := Nat.lt_irrefl _
      simp only [hnot, ↓reduceDIte]
      have heq_aff : (⟨affineMarker P.q (jV v) 0
          (permTest_rawOf P L hX M.hSize k k₂ w (u, v) 3).1,
          Nat.mod_lt _ hq_pos⟩ : Fin P.q) =
          aff (permTest_rawOf P L hX M.hSize k k₂ w (u, v) 3) := rfl
      simp only [heq_aff, aff.apply_eq_iff_eq]
    have hdU_eq : dU_R (pCUV v mIdx) = dU_R (pRawUV v 3) := by
      unfold dU_R; congr 1; rw [← Equiv.sum_comp aff]
      refine Finset.sum_congr rfl (fun x _ => by rw [hpush x])
    have hsup_eq : Finset.univ.sup' (fin_univ_nonempty hq_pos) (pCUV v mIdx) =
        Finset.univ.sup' (fin_univ_nonempty hq_pos) (pRawUV v 3) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ (fun y _ => ?_)
        rw [← aff.apply_symm_apply y, hpush]
        exact Finset.le_sup' (pRawUV v 3) (Finset.mem_univ (aff.symm y))
      · refine Finset.sup'_le _ _ (fun x _ => ?_)
        rw [← hpush x]
        exact Finset.le_sup' (pCUV v mIdx) (Finset.mem_univ (aff x))
    unfold V_R; rw [hdU_eq, hsup_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun ℓ _ => ?_)
  rw [← Finset.mul_sum]
  by_cases hℓ : ℓ.1 < P.lSig - 1
  · have heq : (∑ v : Fin M.size, (V_R hq_pos (pCUV v ℓ) -
        V_R hq_pos (pRawUV v (sigRawSlot P ℓ)))) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ v : Fin M.size, V_R hq_pos (pCUV v ℓ) =
          ∑ v : Fin M.size, V_R hq_pos (pRawUV v (sigRawSlot P ℓ)) := by
        simp_rw [hpC_shift _ ℓ hℓ]
        exact Equiv.sum_comp (permTest_opPerm T P M ℓ)⁻¹
          (fun v' => V_R hq_pos (pRawUV v' (sigRawSlot P ℓ)))
      rw [h1, sub_self]
    rw [heq, mul_zero]
  · have hm_eq : ℓ = mIdx := Fin.ext (by have hlt := ℓ.2; dsimp [mIdx]; omega)
    subst hm_eq
    have heq : (∑ v : Fin M.size, (V_R hq_pos (pCUV v mIdx) -
        V_R hq_pos (pRawUV v (sigRawSlot P mIdx)))) = 0 :=
      Finset.sum_eq_zero (fun v _ => by rw [hVm_zero v, sub_self])
    rw [heq, mul_zero]

private noncomputable def psiReadF (nOps : ℕ) (zRaw : Fin 3 → ℝ)
    (zSig : Fin (3 * (nOps - 1) + 1) → ℝ) (u : ℕ) (i : Fin 3) : ℝ :=
  if u = 0 then zRaw i
  else if h : 3 * (u - 1) + i.1 < 3 * (nOps - 1) + 1 then zSig ⟨3 * (u - 1) + i.1, h⟩
  else 0

private lemma psiPolyR_eq_explicit (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ))
    (wordIdx : ℕ → ℕ) (accept : List Bool → Bool) (j : ℕ) (zRaw : Fin 3 → ℝ)
    (zSig : Fin (3 * (nOps - 1) + 1) → ℝ) :
    psiPolyR mWords nOps rels wordIdx accept j zRaw zSig =
      (1 - (if accept (colorMatchVec mWords j) then (1 : ℝ) else 0)) +
      (∑ r : Fin mWords,
        if colorMatchBit j r.1 then (psiReadF nOps zRaw zSig (wordIdx r.1) 0 - zRaw 0) ^ 2
        else 0) +
      (∑ idx : Fin rels.length,
        ((2 ^ idx.1 : ℕ) : ℝ) *
          (psiReadF nOps zRaw zSig rels[idx].1 0 *
            psiReadF nOps zRaw zSig rels[idx].2.1 1 -
            psiReadF nOps zRaw zSig rels[idx].2.2 0 * psiReadF nOps zRaw zSig 0 1)) +
      (∑ u : Fin nOps,
        ((2 ^ (rels.length + u.1) : ℕ) : ℝ) *
          (psiReadF nOps zRaw zSig u.1 0 * psiReadF nOps zRaw zSig u.1 2 -
            psiReadF nOps zRaw zSig 0 0 * psiReadF nOps zRaw zSig 0 2)) +
      (∑ rd : Fin mWords × Fin 3,
        let p := colorPairAt j rd.1.1
        let bEq : ℝ := if p.2 = rd.2 then 1 else 0
        let cEq : ℝ := if p.1 = rd.2 then 1 else 0
        ((2 ^ (rels.length + nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℝ) *
          (bEq * psiReadF nOps zRaw zSig (wordIdx rd.1.1) 0 *
              (psiReadF nOps zRaw zSig (wordIdx rd.1.1) 1 -
               psiReadF nOps zRaw zSig (wordIdx rd.1.1) 2) -
            cEq * psiReadF nOps zRaw zSig 0 0 *
              (psiReadF nOps zRaw zSig 0 1 - psiReadF nOps zRaw zSig 0 2))) := rfl

private lemma permTest_psi_sum_abstract (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (M : FinitePermModel T)
    (col bCol : Fin T.words.length → Fin M.size → Fin 3)
    (hb_eq : ∀ r v, bCol r v = col r ((evalWord M.gens T.words[r])⁻¹ v))
    (hcol : ∀ r v, col r v = bCol r v ↔ evalWord M.gens T.words[r] v = v)
    (jV : Fin M.size → ℕ)
    (hjV_spec : ∀ v (r : Fin P.mWords),
      colorPairAt (jV v) r.1 = (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v))
    (fR : Fin M.size → Fin 3 → ℝ)
    (gC : Fin M.size → Fin (3 * (P.nOps - 1) + 1) → ℝ)
    (hread_id : ∀ v : Fin M.size, ∀ opIdx : ℕ, opIdx < P.nOps → ∀ i : Fin 3,
      (if opIdx = 0 then fR v i
       else if h : 3 * (opIdx - 1) + i.1 < 3 * (P.nOps - 1) + 1 then
         gC v ⟨3 * (opIdx - 1) + i.1, h⟩
       else 0) = fR ((evalOpName T M opIdx)⁻¹ v) i) :
    ∑ v : Fin M.size, psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
      (fR v) (gC v) = (M.size : ℝ) * (1 - (acceptanceFrac T M : ℝ)) := by
  have hterm_v : ∀ v : Fin M.size,
      psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v) (fR v) (gC v) =
      (1 - (if vertexPasses T M v then (1 : ℝ) else 0)) +
      (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
          fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 -
          fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v) 0 * fR v 1)) +
      (∑ op : Fin P.nOps, ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) *
        (fR ((evalOpName T M op.1)⁻¹ v) 0 * fR ((evalOpName T M op.1)⁻¹ v) 2 -
          fR v 0 * fR v 2)) +
      (∑ rd : Fin P.mWords × Fin 3,
        let r := rd.1.1; let d := rd.2
        let bEq : ℝ := if bCol ⟨r, hm ▸ rd.1.2⟩ v = d then 1 else 0
        let cEq : ℝ := if col ⟨r, hm ▸ rd.1.2⟩ v = d then 1 else 0
        ((2 ^ ((opRelList T).length + P.nOps + 3 * r + d.1) : ℕ) : ℝ) *
          (bEq * fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 0 *
            (fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 1 -
             fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 2) -
            cEq * fR v 0 * (fR v 1 - fR v 2))) := by
    intro v
    rw [psiPolyR_eq_explicit]
    have hreadF : ∀ opIdx < P.nOps, ∀ i : Fin 3,
        psiReadF P.nOps (fR v) (gC v) opIdx i = fR ((evalOpName T M opIdx)⁻¹ v) i :=
      fun opIdx hop i => hread_id v opIdx hop i
    have hn_pos : 0 < P.nOps := by rw [hn]; exact totalOps_pos T
    have hread0 : psiReadF P.nOps (fR v) (gC v) 0 0 = fR v 0 := by
      unfold psiReadF; simp only [↓reduceIte]
    have hread01 : psiReadF P.nOps (fR v) (gC v) 0 1 = fR v 1 := by
      unfold psiReadF; simp only [↓reduceIte]
    have hread02 : psiReadF P.nOps (fR v) (gC v) 0 2 = fR v 2 := by
      unfold psiReadF; simp only [↓reduceIte]
    have hacc : T.accept (colorMatchVec P.mWords (jV v)) = vertexPasses T M v := by
      rw [colorMatchVec_of_pairs P.mWords _ (jV v) (hjV_spec v)]
      unfold vertexPasses; congr 1
      refine List.ext_getElem (by simp [hm]) (fun i h1 _h2 => ?_)
      simp only [List.getElem_map, List.getElem_finRange]
      have hi : i < P.mWords := by simpa using h1
      exact decide_eq_decide.mpr (hcol ⟨i, hm ▸ hi⟩ v)
    have hwordSq0 : (∑ r : Fin P.mWords,
        if colorMatchBit (jV v) r.1 then
          (psiReadF P.nOps (fR v) (gC v) (wordNameIdx T r.1) 0 - fR v 0) ^ 2
        else 0) = 0 := by
      refine Finset.sum_eq_zero (fun r _ => ?_)
      by_cases hbit : colorMatchBit (jV v) r.1 = true
      · simp only [hbit, ↓reduceIte]
        have hlt_w : wordNameIdx T r.1 < P.nOps := by rw [hn]; exact wordNameIdx_lt T r.1
        rw [hreadF (wordNameIdx T r.1) hlt_w 0]
        have hp_eq := hjV_spec v r
        have hmatch : col ⟨r.1, hm ▸ r.2⟩ v = bCol ⟨r.1, hm ▸ r.2⟩ v := by
          unfold colorMatchBit at hbit; rw [hp_eq] at hbit; exact of_decide_eq_true hbit
        have hr_lt : r.1 < T.words.length := hm ▸ r.2
        have hfix : evalWord M.gens (T.words[r.1]'hr_lt) v = v := (hcol _ v).mp hmatch
        have hw_eq : evalOpName T M (wordNameIdx T r.1) =
            evalWord M.gens (T.words[r.1]'hr_lt) := by
          rw [evalOpName_wordNameIdx, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hr_lt]
          rfl
        rw [hw_eq, Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm, sub_self, sq, zero_mul]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    have hrel_sum : (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (psiReadF P.nOps (fR v) (gC v) (opRelList T)[idx].1 0 *
          psiReadF P.nOps (fR v) (gC v) (opRelList T)[idx].2.1 1 -
          psiReadF P.nOps (fR v) (gC v) (opRelList T)[idx].2.2 0 *
            psiReadF P.nOps (fR v) (gC v) 0 1)) =
        ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
          (fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
            fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 -
            fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v) 0 * fR v 1) := by
      refine Finset.sum_congr rfl (fun idx _ => ?_)
      have hlt := opRelList_lt T (opRelList T)[idx] (List.getElem_mem idx.2)
      rw [← hn] at hlt
      rw [hreadF _ hlt.1 0, hreadF _ hlt.2.1 1, hreadF _ hlt.2.2 0, hread01]
    have hdiag_sum : (∑ op : Fin P.nOps, ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) *
        (psiReadF P.nOps (fR v) (gC v) op.1 0 * psiReadF P.nOps (fR v) (gC v) op.1 2 -
          psiReadF P.nOps (fR v) (gC v) 0 0 * psiReadF P.nOps (fR v) (gC v) 0 2)) =
        ∑ op : Fin P.nOps, ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) *
          (fR ((evalOpName T M op.1)⁻¹ v) 0 * fR ((evalOpName T M op.1)⁻¹ v) 2 -
            fR v 0 * fR v 2) := by
      refine Finset.sum_congr rfl (fun op _ => ?_)
      rw [hreadF op.1 op.2 0, hreadF op.1 op.2 2, hread0, hread02]
    have hcol_sum : (∑ rd : Fin P.mWords × Fin 3,
        let p := colorPairAt (jV v) rd.1.1
        let bEq : ℝ := if p.2 = rd.2 then 1 else 0
        let cEq : ℝ := if p.1 = rd.2 then 1 else 0
        ((2 ^ ((opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℝ) *
          (bEq * psiReadF P.nOps (fR v) (gC v) (wordNameIdx T rd.1.1) 0 *
              (psiReadF P.nOps (fR v) (gC v) (wordNameIdx T rd.1.1) 1 -
               psiReadF P.nOps (fR v) (gC v) (wordNameIdx T rd.1.1) 2) -
            cEq * psiReadF P.nOps (fR v) (gC v) 0 0 *
              (psiReadF P.nOps (fR v) (gC v) 0 1 -
               psiReadF P.nOps (fR v) (gC v) 0 2))) =
        ∑ rd : Fin P.mWords × Fin 3,
          let r := rd.1.1; let d := rd.2
          let bEq : ℝ := if bCol ⟨r, hm ▸ rd.1.2⟩ v = d then 1 else 0
          let cEq : ℝ := if col ⟨r, hm ▸ rd.1.2⟩ v = d then 1 else 0
          ((2 ^ ((opRelList T).length + P.nOps + 3 * r + d.1) : ℕ) : ℝ) *
            (bEq * fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 0 *
              (fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 1 -
               fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 2) -
              cEq * fR v 0 * (fR v 1 - fR v 2)) := by
      refine Finset.sum_congr rfl (fun rd _ => ?_)
      have hlt_w : wordNameIdx T rd.1.1 < P.nOps := by rw [hn]; exact wordNameIdx_lt T rd.1.1
      have hp_eq := hjV_spec v rd.1
      dsimp only
      rw [hp_eq, hreadF _ hlt_w 0, hreadF _ hlt_w 1, hreadF _ hlt_w 2, hread0, hread01, hread02]
    rw [hacc]
    rw [hwordSq0, add_zero, hrel_sum, hdiag_sum, hcol_sum]
  simp_rw [hterm_v, Finset.sum_add_distrib]
  have hs1 : ∑ v : Fin M.size, (1 - (if vertexPasses T M v then (1 : ℝ) else 0)) =
      (M.size : ℝ) * (1 - (acceptanceFrac T M : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    unfold acceptanceFrac
    have hM_posR : (0 : ℝ) < (M.size : ℝ) := Nat.cast_pos.mpr M.hSize
    have hc_eq : (∑ v : Fin M.size, if vertexPasses T M v then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun v : Fin M.size => vertexPasses T M v = true)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
    rw [hc_eq]; push_cast; field_simp [hM_posR.ne']
  have hs2 : ∑ v : Fin M.size, ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
      (fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
        fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 -
        fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v) 0 * fR v 1) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun idx _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hrel_eq := evalOpName_rel_eq T M (opRelList T)[idx] (List.getElem_mem idx.2)
    have hcomp : ∑ v : Fin M.size,
        fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
          fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 =
        ∑ v' : Fin M.size,
          fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v') 0 * fR v' 1 := by
      rw [hrel_eq, mul_inv_rev]
      exact Equiv.sum_comp (evalOpName T M (opRelList T)[idx].2.1)⁻¹
        (fun v' => fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v') 0 * fR v' 1)
    rw [hcomp, sub_self, mul_zero]
  have hs3 : ∑ v : Fin M.size, ∑ op : Fin P.nOps,
      ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) *
        (fR ((evalOpName T M op.1)⁻¹ v) 0 * fR ((evalOpName T M op.1)⁻¹ v) 2 -
          fR v 0 * fR v 2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun op _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hcomp := Equiv.sum_comp (evalOpName T M op.1)⁻¹ (fun v' => fR v' 0 * fR v' 2)
    rw [hcomp, sub_self, mul_zero]
  have hs4 : ∑ v : Fin M.size, ∑ rd : Fin P.mWords × Fin 3,
      ((2 ^ ((opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℝ) *
        ((if bCol ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
          fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 0 *
          (fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 1 -
           fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 2) -
          (if col ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
            fR v 0 * (fR v 1 - fR v 2)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun rd _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    let r_w : Fin T.words.length := ⟨rd.1.1, hm ▸ rd.1.2⟩
    have hw_eq : evalOpName T M (wordNameIdx T rd.1.1) = evalWord M.gens T.words[r_w] := by
      rw [evalOpName_wordNameIdx, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem r_w.2]
      rfl
    have hcomp := Equiv.sum_comp (evalWord M.gens T.words[r_w])⁻¹
      (fun v' => (if col r_w v' = rd.2 then (1 : ℝ) else 0) *
        fR v' 0 * (fR v' 1 - fR v' 2))
    simp_rw [hw_eq, hb_eq]
    rw [hcomp, sub_self, mul_zero]
  rw [hs1, hs2, hs3, hs4, add_zero, add_zero, add_zero]

private lemma permTest_psi_sum (T : PermTest) (P : CompilerParams) (L : LossTable)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T) (hX : L.X = P.M)
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ)
    (col bCol : Fin T.words.length → Fin M.size → Fin 3)
    (hb_eq : ∀ r v, bCol r v = col r ((evalWord M.gens T.words[r])⁻¹ v))
    (hcol : ∀ r v, col r v = bCol r v ↔ evalWord M.gens T.words[r] v = v)
    (jV : Fin M.size → ℕ)
    (hjV_spec : ∀ v (r : Fin P.mWords),
      colorPairAt (jV v) r.1 = (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v))
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (u : Fin k.1) :
    let pRawUV (v : Fin M.size) (s : Fin 4) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_rawOf P L hX M.hSize k k₂ w (u, v) s = x then μ w else 0
    let pCUV (v : Fin M.size) (ℓ : Fin P.lSig) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ = x
        then μ w else 0
    ∑ v : Fin M.size, psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
      (fun i => F_R (pRawUV v ⟨i.1, by omega⟩))
      (fun ℓ => F_R (pCUV v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
    (M.size : ℝ) * (1 - (acceptanceFrac T M : ℝ)) := by
  intro pRawUV pCUV
  have hlSig_eq : P.lSig = 3 * (P.nOps - 1) + 1 := rfl
  let fR (v : Fin M.size) (i : Fin 3) : ℝ := F_R (pRawUV v ⟨i.1, by omega⟩)
  let gC (v : Fin M.size) (ℓ : Fin (3 * (P.nOps - 1) + 1)) : ℝ :=
    F_R (pCUV v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
  refine permTest_psi_sum_abstract T P hm hn M col bCol hb_eq hcol jV hjV_spec fR gC ?_
  intro v opIdx hop i
  by_cases h0 : opIdx = 0
  · subst h0; simp [evalOpName_zero]
  · have hi3 := i.2
    have hlt_sig : 3 * (opIdx - 1) + i.1 < 3 * (P.nOps - 1) + 1 := by omega
    have hlt_m : 3 * (opIdx - 1) + i.1 < P.lSig - 1 := by rw [hlSig_eq]; omega
    simp only [h0, ↓reduceIte, hlt_sig, ↓reduceDIte]
    let ℓ_op : Fin P.lSig := ⟨3 * (opIdx - 1) + i.1, by unfold CompilerParams.lSig; exact hlt_sig⟩
    have hlt_op : ℓ_op.1 < P.lSig - 1 := hlt_m
    have hpC : pCUV v ℓ_op = pRawUV ((permTest_opPerm T P M ℓ_op)⁻¹ v) (sigRawSlot P ℓ_op) := by
      ext x; dsimp only [pCUV, pRawUV, permTest_centerOfRaw]; simp only [hlt_op, ↓reduceDIte]
    have hop_eq : permTest_opPerm T P M ℓ_op = evalOpName T M opIdx := by
      dsimp only [permTest_opPerm, ℓ_op]; simp only [hlt_m, ↓reduceIte]; congr 1; omega
    have hslot_eq : sigRawSlot P ℓ_op = ⟨i.1, by omega⟩ := by
      unfold sigRawSlot; simp only [hlt_op, ↓reduceDIte]; ext; dsimp only [ℓ_op]; omega
    dsimp only [gC]
    change F_R (pCUV v ℓ_op) = fR ((evalOpName T M opIdx)⁻¹ v) i
    rw [hpC, hop_eq, hslot_eq]

private lemma permTest_pr_sum (T : PermTest) (P : CompilerParams) (L : LossTable) (hX : L.X = P.M)
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ) (jV : Fin M.size → ℕ)
    (cSig : Fin P.lSig → Fin P.q → ℕ)
    (B₀ : Finset (Word L.X (k.1 * M.size + k₂)))
    (hB₀_sig : ∀ w ∈ B₀, ∀ v ℓ e,
      wordCount (permTest_errOf T P L hX M k k₂ jV w v ℓ) e = cSig ℓ e)
    (μ : Word L.X (k.1 * M.size + k₂) → ℝ) (hμ_sum : ∑ w ∈ B₀, μ w = 1)
    (hsupp : ∀ w, w ∉ B₀ → μ w = 0) :
    let prUV (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) : ℝ :=
      ∑ w : Word L.X (k.1 * M.size + k₂),
        if permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
        then μ w else 0
    ∑ u : Fin k.1, ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * prUV u v ℓ =
      ((k.1 * M.size : ℕ) : ℝ) * ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
        ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e := by
  intro prUV
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let e0 : Fin P.q := ⟨0, hq_pos⟩
  have hswap : (∑ u : Fin k.1, ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig,
      (P.aSig ℓ.1 : ℝ) * prUV u v ℓ) =
      ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ u : Fin k.1, prUV u v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ => by rw [Finset.mul_sum]))
  rw [hswap]
  have hpr_vℓ : ∀ v : Fin M.size, ∀ ℓ : Fin P.lSig,
      (P.aSig ℓ.1 : ℝ) * (∑ u : Fin k.1, prUV u v ℓ) =
        (k.1 : ℝ) * ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e := by
    intro v ℓ
    have : NeZero P.q := ⟨hq_pos.ne'⟩
    have hk_posR : (0 : ℝ) < k.1 := Nat.cast_pos.mpr k.2
    have hcost_eq : (k.1 : ℝ) * ∑ e : Fin P.q,
        ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e =
        ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => by field_simp [hk_posR.ne'])
    rw [hcost_eq]
    dsimp only [prUV]
    rw [Finset.sum_comm]
    have hsum_w : (∑ w : Word L.X (k.1 * M.size + k₂), ∑ u : Fin k.1,
        if permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
        then μ w else 0) =
        ∑ w ∈ B₀, μ w * ∑ u : Fin k.1,
          if permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
            permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
          then (1 : ℝ) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ B₀) (fun w _ hw => by simp [hsupp w hw])]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
    rw [hsum_w, Finset.mul_sum]
    have hw_const : ∀ w ∈ B₀, (P.aSig ℓ.1 : ℝ) * (μ w * ∑ u : Fin k.1,
        if permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
          permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
        then (1 : ℝ) else 0) =
        μ w * ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by
      intro w hw
      have hw_cnt := hB₀_sig w hw v ℓ
      have hsum_e : ∑ u : Fin k.1,
          (if permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0 then (P.aSig ℓ.1 : ℝ) else 0) =
          ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by
        have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Fin k.1))
          (permTest_errOf T P L hX M k k₂ jV w v ℓ)
          (fun u => if permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0
            then (P.aSig ℓ.1 : ℝ) else 0)
        rw [← hpart]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hc_e : (Finset.univ.filter
            (fun u : Fin k.1 => permTest_errOf T P L hX M k k₂ jV w v ℓ u = e)).card =
            cSig ℓ e := hw_cnt e
        by_cases he0 : e.1 = 0
        · have he_eq0 : e = e0 := Fin.ext he0
          subst he_eq0
          have h0 : ∑ u ∈ Finset.univ.filter
              (fun u : Fin k.1 => permTest_errOf T P L hX M k k₂ jV w v ℓ u = e0),
              (if permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0
                then (P.aSig ℓ.1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero (fun u hu => by
              have hthis : permTest_errOf T P L hX M k k₂ jV w v ℓ u = 0 :=
                (Finset.mem_filter.mp hu).2.trans (Fin.ext (Nat.zero_mod P.q).symm)
              simp [hthis])
          rw [h0]; simp only [gibbsSigCost, he0, ↓reduceIte, mul_zero]
        · have he_ne0 : e ≠ 0 := fun h => he0 (by rw [h]; exact Nat.zero_mod P.q)
          have h1 : ∑ u ∈ Finset.univ.filter
              (fun u : Fin k.1 => permTest_errOf T P L hX M k k₂ jV w v ℓ u = e),
              (if permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0
                then (P.aSig ℓ.1 : ℝ) else 0) =
              (cSig ℓ e : ℝ) * (P.aSig ℓ.1 : ℝ) := by
            have hconst : ∀ u ∈ Finset.univ.filter
                (fun u : Fin k.1 => permTest_errOf T P L hX M k k₂ jV w v ℓ u = e),
                (if permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0
                  then (P.aSig ℓ.1 : ℝ) else 0) = (P.aSig ℓ.1 : ℝ) := by
              intro u hu; simp [(Finset.mem_filter.mp hu).2, he_ne0]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc_e, nsmul_eq_mul]
          rw [h1]; simp [gibbsSigCost, he0]
      have herr_ne : ∀ u : Fin k.1,
          (permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
            permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ) ↔
          (permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0) :=
        fun _ => sub_ne_zero.symm
      simp_rw [herr_ne]
      calc
        (P.aSig ℓ.1 : ℝ) * (μ w * ∑ u : Fin k.1,
            if permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0 then (1 : ℝ) else 0)
            = μ w * ∑ u : Fin k.1,
                if permTest_errOf T P L hX M k k₂ jV w v ℓ u ≠ 0
                then (P.aSig ℓ.1 : ℝ) else 0 := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
        _ = μ w * ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by rw [hsum_e]
    rw [Finset.sum_congr rfl hw_const, ← Finset.sum_mul, hμ_sum, one_mul]
  simp_rw [hpr_vℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  push_cast; ring

private lemma permTest_buf_sum (P : CompilerParams) (L : LossTable) (hX : L.X = P.M)
    {M_size : ℕ} (hM : 0 < M_size) (k : ℕ+) (k₂ : ℕ) (cBuf : Fin P.N_buf → ℕ)
    (B₀ : Finset (Word L.X (k.1 * M_size + k₂)))
    (hB₀_buf : ∀ w ∈ B₀, ∀ v y,
      wordCount (fun u : Fin k.1 => permTest_bufOf P L hX hM k k₂ w (u, v)) y = cBuf y)
    (μ : Word L.X (k.1 * M_size + k₂) → ℝ) (hμ_sum : ∑ w ∈ B₀, μ w = 1)
    (hsupp : ∀ w, w ∉ B₀ → μ w = 0) :
    let pBufUV (u : Fin k.1) (v : Fin M_size) (y : Fin P.N_buf) : ℝ :=
      ∑ w : Word L.X (k.1 * M_size + k₂),
        if permTest_bufOf P L hX hM k k₂ w (u, v) = y then μ w else 0
    ∑ u : Fin k.1, ∑ v : Fin M_size, ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y =
      ((k.1 * M_size : ℕ) : ℝ) * ∑ y : Fin P.N_buf,
        ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y := by
  intro pBufUV
  rw [Finset.sum_comm]
  have hbuf_v : ∀ v : Fin M_size,
      (∑ u : Fin k.1, ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y) =
        (k.1 : ℝ) * ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y := by
    intro v
    have hk_posR : (0 : ℝ) < k.1 := Nat.cast_pos.mpr k.2
    have hcost_eq : (k.1 : ℝ) * ∑ y : Fin P.N_buf,
        ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y =
        ∑ y : Fin P.N_buf, (cBuf y : ℝ) * gibbsBufCost P y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by field_simp [hk_posR.ne'])
    rw [hcost_eq]
    dsimp only [pBufUV]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap2 : (∑ y : Fin P.N_buf, ∑ u : Fin k.1, ∑ w : Word L.X (k.1 * M_size + k₂),
        (if permTest_bufOf P L hX hM k k₂ w (u, v) = y then μ w else 0) * gibbsBufCost P y) =
        ∑ w ∈ B₀, μ w * ∑ u : Fin k.1, ∑ y : Fin P.N_buf,
          if permTest_bufOf P L hX hM k k₂ w (u, v) = y then gibbsBufCost P y else 0 := by
      rw [Finset.sum_comm]
      have h1 : (∑ u : Fin k.1, ∑ y : Fin P.N_buf, ∑ w : Word L.X (k.1 * M_size + k₂),
          (if permTest_bufOf P L hX hM k k₂ w (u, v) = y then μ w else 0) * gibbsBufCost P y) =
          ∑ w : Word L.X (k.1 * M_size + k₂), μ w * ∑ u : Fin k.1, ∑ y : Fin P.N_buf,
            if permTest_bufOf P L hX hM k k₂ w (u, v) = y then gibbsBufCost P y else 0 := by
        rw [Finset.sum_comm]
        have h2 : (∑ y : Fin P.N_buf, ∑ u : Fin k.1, ∑ w : Word L.X (k.1 * M_size + k₂),
            (if permTest_bufOf P L hX hM k k₂ w (u, v) = y then μ w else 0) *
              gibbsBufCost P y) =
            ∑ y : Fin P.N_buf, ∑ w : Word L.X (k.1 * M_size + k₂), ∑ u : Fin k.1,
              (if permTest_bufOf P L hX hM k k₂ w (u, v) = y then μ w else 0) *
                gibbsBufCost P y :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        rw [h2, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
      rw [h1, ← Finset.sum_subset (Finset.subset_univ B₀) (fun w _ hw => by simp [hsupp w hw])]
    rw [hswap2]
    have hw_const : ∀ w ∈ B₀, μ w * (∑ u : Fin k.1, ∑ y : Fin P.N_buf,
        if permTest_bufOf P L hX hM k k₂ w (u, v) = y then gibbsBufCost P y else 0) =
        μ w * ∑ y : Fin P.N_buf, (cBuf y : ℝ) * gibbsBufCost P y := by
      intro w hw
      have hw_cnt := hB₀_buf w hw v
      have hsum_u : ∑ u : Fin k.1, ∑ y : Fin P.N_buf,
          (if permTest_bufOf P L hX hM k k₂ w (u, v) = y then gibbsBufCost P y else 0) =
          ∑ y : Fin P.N_buf, (cBuf y : ℝ) * gibbsBufCost P y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hconst : ∑ u : Fin k.1,
            (if permTest_bufOf P L hX hM k k₂ w (u, v) = y then gibbsBufCost P y else 0) =
            ((Finset.univ.filter (fun u : Fin k.1 =>
              permTest_bufOf P L hX hM k k₂ w (u, v) = y)).card : ℝ) * gibbsBufCost P y := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hconst, show (Finset.univ.filter (fun u : Fin k.1 =>
          permTest_bufOf P L hX hM k k₂ w (u, v) = y)).card = cBuf y from hw_cnt y]
      rw [hsum_u]
    rw [Finset.sum_congr rfl hw_const, ← Finset.sum_mul, hμ_sum, one_mul]
  simp_rw [hbuf_v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

private lemma permTest_B0_feasible (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D)
    (P : CompilerParams) (L : LossTable) (hP_exact : P.D = D ∧ P.r0 = r0 ∧ P.rt = rt)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (hX : L.X = P.M) (hQ : L.Q = P.M0 * P.M0 + P.M0 ^ P.q) (hA : L.A = 2 * (P.q * P.N_buf))
    (hc : ∀ x q a, L.c x q a = permTestToLossTable_c T P
      (Fin.cast hX x) (Fin.cast hQ q) (Fin.cast hA a))
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ)
    (col bCol : Fin T.words.length → Fin M.size → Fin 3)
    (hb_eq : ∀ r v, bCol r v = col r ((evalWord M.gens T.words[r])⁻¹ v))
    (hcol : ∀ r v, col r v = bCol r v ↔ evalWord M.gens T.words[r] v = v)
    (jV : Fin M.size → ℕ)
    (hjV_spec : ∀ v, jV v < 9 ^ P.mWords ∧ ∀ r : Fin P.mWords,
      colorPairAt (jV v) r.1 = (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v))
    (cSig : Fin P.lSig → Fin P.q → ℕ) (cBuf : Fin P.N_buf → ℕ)
    (B₀ : Finset (Word L.X (k.1 * M.size + k₂))) (hB₀_ne : B₀.Nonempty)
    (hB₀_sig : ∀ w ∈ B₀, ∀ v ℓ e,
      wordCount (permTest_errOf T P L hX M k k₂ jV w v ℓ) e = cSig ℓ e)
    (hB₀_buf : ∀ w ∈ B₀, ∀ v y,
      wordCount (fun u : Fin k.1 => permTest_bufOf P L hX M.hSize k k₂ w (u, v)) y = cBuf y)
    (hbudget :
      let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
        ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e
      let dB_type : ℝ := ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y
      ((k.1 * M.size + k₂ : ℕ) : ℝ) * (rt : ℝ) ≤
        ((k.1 * M.size : ℕ) : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
          dS_type - dB_type - (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ)))) :
    let b : ℕ+ := ⟨k.1 * M.size + k₂, Nat.add_pos_left (Nat.mul_pos k.2 M.hSize) k₂⟩
    ∃ dec : JDecoder L b.1, IsJFeasible L b D B₀ dec := by
  classical
  intro b
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  let coordEquiv := permTest_coordEquiv k M.hSize k₂
  rw [posterior_risk_1_2_J L b D B₀ hB₀_ne]
  intro μ hμ hsupp
  have hμ_sumB : ∑ w ∈ B₀, μ w = 1 := by
    rw [← hμ.2]
    exact Finset.sum_subset (Finset.subset_univ B₀) (fun w _ hw => hsupp w hw)
  have hpos_split : (∑ pos : Fin b.1, g L (fun x => ∑ w : Word L.X b.1,
      if w pos = x then μ w else 0)) =
      (∑ u : Fin k.1, ∑ v : Fin M.size, g L (fun x => ∑ w : Word L.X b.1,
        if w (coordEquiv (Sum.inl (u, v))) = x then μ w else 0)) +
      ∑ t : Fin k₂, g L (fun x => ∑ w : Word L.X b.1,
        if w (coordEquiv (Sum.inr t)) = x then μ w else 0) := by
    rw [← Equiv.sum_comp coordEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [hpos_split]
  have htail_le : ∑ t : Fin k₂, g L (fun x => ∑ w : Word L.X b.1,
      if w (coordEquiv (Sum.inr t)) = x then μ w else 0) ≤
      (k₂ : ℝ) * ((P.P0 : ℝ) / (P.denom : ℝ)) := by
    calc
      _ ≤ ∑ _t : Fin k₂, ((P.P0 : ℝ) / (P.denom : ℝ)) := by
        refine Finset.sum_le_sum (fun t _ => permTest_g_le_P0_aux T P L hX hQ hA hc ?_)
        exact ⟨fun x => Finset.sum_nonneg (fun w _ =>
            by split_ifs <;> [exact hμ.1 w; exact le_rfl]),
          by rw [Finset.sum_comm]; simp [hμ.2]⟩
      _ = (k₂ : ℝ) * ((P.P0 : ℝ) / (P.denom : ℝ)) := by simp
  let pRawUV (u : Fin k.1) (v : Fin M.size) (s : Fin 4) (x : Fin P.q) : ℝ :=
    ∑ w : Word L.X (k.1 * M.size + k₂),
      if permTest_rawOf P L hX M.hSize k k₂ w (u, v) s = x then μ w else 0
  let pBufUV (u : Fin k.1) (v : Fin M.size) (y : Fin P.N_buf) : ℝ :=
    ∑ w : Word L.X (k.1 * M.size + k₂),
      if permTest_bufOf P L hX M.hSize k k₂ w (u, v) = y then μ w else 0
  let pCUV (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) (x : Fin P.q) : ℝ :=
    ∑ w : Word L.X (k.1 * M.size + k₂),
      if permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ = x
      then μ w else 0
  let prUV (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) : ℝ :=
    ∑ w : Word L.X (k.1 * M.size + k₂),
      if permTest_sigOf P L hX M.hSize k k₂ w (u, v) ℓ ≠
        permTest_centerOfRaw T P M k jV (permTest_rawOf P L hX M.hSize k k₂ w) u v ℓ
      then μ w else 0
  have huv_bound : ∀ u : Fin k.1, ∀ v : Fin M.size,
      g L (fun x => ∑ w : Word L.X b.1,
        if w (coordEquiv (Sum.inl (u, v))) = x then μ w else 0) ≤
      ((P.B : ℝ) +
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) +
        (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
          (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
          (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
        ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y) / (P.denom : ℝ) :=
    fun u v => permTest_uv_bound T P L hm hn hr hX hQ hA hc M k k₂ jV
      (fun v' => (hjV_spec v').1) μ hμ u v
  have hV_sum_zero : ∀ u : Fin k.1,
      ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        (V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) = 0 :=
    fun u => permTest_V_sum_zero T P L hX M k k₂ jV μ u
  have hpsi_sum : ∀ u : Fin k.1,
      ∑ v : Fin M.size, psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
        (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
        (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
      (M.size : ℝ) * (1 - (acceptanceFrac T M : ℝ)) :=
    fun u => permTest_psi_sum T P L hm hn hX M k k₂ col bCol hb_eq hcol jV
      (fun v => (hjV_spec v).2) μ u
  have hpr_sum : ∑ u : Fin k.1, ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig,
      (P.aSig ℓ.1 : ℝ) * prUV u v ℓ =
      ((k.1 * M.size : ℕ) : ℝ) * ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
        ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e :=
    permTest_pr_sum T P L hX M k k₂ jV cSig B₀ hB₀_sig μ hμ_sumB hsupp
  have hbuf_sum : ∑ u : Fin k.1, ∑ v : Fin M.size, ∑ y : Fin P.N_buf,
      pBufUV u v y * gibbsBufCost P y =
      ((k.1 * M.size : ℕ) : ℝ) * ∑ y : Fin P.N_buf,
        ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y :=
    permTest_buf_sum P L hX M.hSize k k₂ cBuf B₀ hB₀_buf μ hμ_sumB hsupp
  have hact_sum_le : ∑ u : Fin k.1, ∑ v : Fin M.size, g L (fun x => ∑ w : Word L.X b.1,
      if w (coordEquiv (Sum.inl (u, v))) = x then μ w else 0) ≤
      ((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
        (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
        (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
        (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) / (P.denom : ℝ) := by
    calc
      _ ≤ ∑ u : Fin k.1, ∑ v : Fin M.size,
          (((P.B : ℝ) +
            ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) +
            (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
              (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
              (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
            ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y) / (P.denom : ℝ)) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => huv_bound u v))
      _ = (∑ u : Fin k.1, ∑ v : Fin M.size,
          ((P.B : ℝ) +
            ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) +
            (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
              (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
              (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
            ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y)) / (P.denom : ℝ) := by
        simp_rw [← finset_sum_div]
      _ = _ := by
        refine congrArg (· / (P.denom : ℝ)) ?_
        have hsplit_sig : ∀ u v, (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ)))) =
            (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * prUV u v ℓ) +
            ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              (V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) := by
          intro u v; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun ℓ _ => by ring)
        simp_rw [hsplit_sig, Finset.sum_add_distrib, ← Finset.mul_sum, hV_sum_zero,
          hpsi_sum, hpr_sum, hbuf_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have hD_eq : (P.denom : ℝ) * (D : ℝ) = (P.P0 : ℝ) - (rt : ℝ) := by
    have hden_def : P.denom = (P.P0 - P.rt) / P.D := rfl
    have hdenR : (P.denom : ℝ) = ((P.P0 : ℝ) - (rt : ℝ)) / (D : ℝ) := by
      rw [hden_def, hP_exact.2.2, hP_exact.1]
      push_cast; rfl
    have hD_ne : (D : ℝ) ≠ 0 := (by exact_mod_cast hD0.ne')
    rw [hdenR, div_mul_cancel₀ _ hD_ne]
  have hP0_eq : (P.P0 : ℝ) = (P.B : ℝ) + ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1) := by
    unfold CompilerParams.P0 CompilerParams.P0_nat
    have hle : 1 ≤ P.B + P.lSig * P.kPow + P.h := by have := P.B_pos; omega
    rw [Nat.cast_sub hle]; push_cast; ring
  have htot_mul : ((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
        (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
        (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
        (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) + (k₂ : ℝ) * (P.P0 : ℝ) ≤
      (b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ)) := by
    have hb_cast : (b.1 : ℝ) = ((k.1 * M.size : ℕ) : ℝ) + (k₂ : ℝ) := by
      dsimp [b]; push_cast; rfl
    rw [hD_eq, hb_cast]
    have hbd := hbudget
    dsimp only at hbd
    have hb_cast' : ((k.1 * M.size + k₂ : ℕ) : ℝ) = ((k.1 * M.size : ℕ) : ℝ) + (k₂ : ℝ) := by
      push_cast; rfl
    rw [hb_cast'] at hbd
    rw [hP0_eq]
    set dS := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e
    set dB := ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y
    set acc := (acceptanceFrac T M : ℝ)
    set km := ((k.1 * M.size : ℕ) : ℝ)
    ring_nf at hbd ⊢
    linarith only [hbd]
  calc
    _ ≤ ((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
          (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
          (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
          (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) / (P.denom : ℝ) +
        (k₂ : ℝ) * ((P.P0 : ℝ) / (P.denom : ℝ)) := add_le_add hact_sum_le htail_le
    _ = (((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
          (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
          (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
          (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) + (k₂ : ℝ) * (P.P0 : ℝ)) /
          (P.denom : ℝ) := by ring
    _ ≤ ((b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ))) / (P.denom : ℝ) :=
        div_le_div_of_nonneg_right htot_mul hden_pos.le
    _ = (b.1 : ℝ) * (D : ℝ) := by field_simp [hden_pos.ne']

private lemma nat_pow_split_real (q lSig T_tag N_buf k M_size k₂ X b : ℕ)
    (hX : X = q ^ (4 + lSig) * T_tag * N_buf) (hb : b = k * M_size + k₂) :
    ((X ^ b : ℕ) : ℝ) =
      ((q : ℝ) ^ 4 * (T_tag : ℝ)) ^ (k * M_size) *
      ((((q : ℝ) ^ k) ^ M_size) ^ lSig) *
      (((N_buf : ℝ) ^ k) ^ M_size) *
      (X : ℝ) ^ k₂ := by
  rw [hb, pow_add]
  have hnat : X ^ (k * M_size) =
      (q ^ 4 * T_tag) ^ (k * M_size) * ((q ^ k) ^ M_size) ^ lSig *
        (N_buf ^ k) ^ M_size := by
    rw [hX, mul_pow, mul_pow, pow_add, mul_pow]
    have h1 : (q ^ lSig) ^ (k * M_size) = ((q ^ k) ^ M_size) ^ lSig := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [h1]; ring
  conv_lhs => rw [Nat.cast_mul, hnat]
  push_cast; ring

private lemma permTest_type_set_feasible_and_card_aux (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (_hD1 : D < 1) (_hr0 : 0 < r0) (_hrt1 : r0 / 2 ≤ rt) (_hrt2 : rt ≤ r0)
    (P : CompilerParams) (L : LossTable) (hP_exact : P.D = D ∧ P.r0 = r0 ∧ P.rt = rt)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (hX : L.X = P.M) (hQ : L.Q = P.M0 * P.M0 + P.M0 ^ P.q) (hA : L.A = 2 * (P.q * P.N_buf))
    (hc : ∀ x q a, L.c x q a = permTestToLossTable_c T P
      (Fin.cast hX x) (Fin.cast hQ q) (Fin.cast hA a))
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ)
    (cSig : Fin P.lSig → Fin P.q → ℕ)
    (hcSig : ∀ ℓ, ∑ e, cSig ℓ e = k.1)
    (cBuf : Fin P.N_buf → ℕ) (hcBuf : ∑ y, cBuf y = k.1)
    (hbudget :
      let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
        ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e
      let dB_type : ℝ := ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y
      ((k.1 * M.size + k₂ : ℕ) : ℝ) * (rt : ℝ) ≤
        ((k.1 * M.size : ℕ) : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
          dS_type - dB_type - (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ)))) :
    let b : ℕ+ := ⟨k.1 * M.size + k₂, Nat.add_pos_left (Nat.mul_pos k.2 M.hSize) k₂⟩
    ∃ B : Finset (Word L.X b.1), B.Nonempty ∧
      (∃ dec : JDecoder L b.1, IsJFeasible L b D B dec) ∧
      ((B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) =
        (∏ ℓ : Fin P.lSig,
          (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
            ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size) *
        (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ)) ^ M.size := by
  classical
  intro b
  let col : Fin T.words.length → Fin M.size → Fin 3 := fun r =>
    Classical.choose (perm_three_coloring M.size (evalWord M.gens T.words[r]))
  have hcol0 : ∀ r v, col r v = col r ((evalWord M.gens T.words[r])⁻¹ v) ↔
      evalWord M.gens T.words[r] v = v := fun r =>
    Classical.choose_spec (perm_three_coloring M.size (evalWord M.gens T.words[r]))
  let bCol : Fin T.words.length → Fin M.size → Fin 3 := fun r v =>
    col r ((evalWord M.gens T.words[r])⁻¹ v)
  let jV : Fin M.size → ℕ := fun v =>
    Classical.choose (exists_colorDatum_of_pairs P.mWords
      (fun r => (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v)))
  have hjV_spec : ∀ v, jV v < 9 ^ P.mWords ∧ ∀ r : Fin P.mWords,
      colorPairAt (jV v) r.1 = (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v) := fun v =>
    Classical.choose_spec (exists_colorDatum_of_pairs P.mWords
      (fun r => (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v)))
  let B₀ : Finset (Word L.X b.1) := Finset.univ.filter (fun w =>
    (∀ v : Fin M.size, ∀ ℓ : Fin P.lSig, ∀ e : Fin P.q,
      wordCount (permTest_errOf T P L hX M k k₂ jV w v ℓ) e = cSig ℓ e) ∧
    (∀ v : Fin M.size, ∀ y : Fin P.N_buf,
      wordCount (fun u : Fin k.1 => permTest_bufOf P L hX M.hSize k k₂ w (u, v)) y = cBuf y))
  obtain ⟨hB₀_card, hB₀_ne⟩ :=
    permTest_B0_card_and_nonempty T P L hX M k k₂ jV cSig hcSig cBuf hcBuf
  have hB₀_sig : ∀ w ∈ B₀, ∀ v ℓ e,
      wordCount (permTest_errOf T P L hX M k k₂ jV w v ℓ) e = cSig ℓ e :=
    fun w hw => (Finset.mem_filter.mp hw).2.1
  have hB₀_buf : ∀ w ∈ B₀, ∀ v y,
      wordCount (fun u : Fin k.1 => permTest_bufOf P L hX M.hSize k k₂ w (u, v)) y = cBuf y :=
    fun w hw => (Finset.mem_filter.mp hw).2.2
  have hfeas : ∃ dec : JDecoder L b.1, IsJFeasible L b D B₀ dec :=
    permTest_B0_feasible T hD0 P L hP_exact hm hn hr hX hQ hA hc M k k₂ col bCol
      (fun _ _ => rfl) hcol0 jV hjV_spec cSig cBuf B₀ hB₀_ne hB₀_sig hB₀_buf hbudget
  refine ⟨B₀, hB₀_ne, hfeas, ?_⟩
  have hX_split : ((L.X ^ b.1 : ℕ) : ℝ) =
      ((P.q : ℝ) ^ 4 * (P.T_tag : ℝ)) ^ (k.1 * M.size) *
      ((((P.q : ℝ) ^ k.1) ^ M.size) ^ P.lSig) *
      (((P.N_buf : ℝ) ^ k.1) ^ M.size) *
      (L.X : ℝ) ^ k₂ :=
    nat_pow_split_real P.q P.lSig P.T_tag P.N_buf k.1 M.size k₂ L.X b.1
      (by rw [hX]; rfl) rfl
  have hprod_sig : ∏ ℓ : Fin P.lSig,
      (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size =
      (∏ ℓ : Fin P.lSig, ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) ^ M.size) /
        ((((P.q : ℝ) ^ k.1) ^ M.size) ^ P.lSig) := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow]
  have hB₀_cardR : (B₀.card : ℝ) =
      ((P.q : ℝ) ^ 4 * (P.T_tag : ℝ)) ^ (k.1 * M.size) *
      (∏ ℓ : Fin P.lSig, ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) ^ M.size) *
      (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card : ℝ) ^ M.size) *
      (L.X : ℝ) ^ k₂ := by
    rw [hB₀_card]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  rw [hB₀_cardR, hX_split, hprod_sig, div_pow, Nat.cast_pow]
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  set d1 : ℝ := ((P.q : ℝ) ^ 4 * (P.T_tag : ℝ)) ^ (k.1 * M.size)
  set d2 : ℝ := (((P.q : ℝ) ^ k.1) ^ M.size) ^ P.lSig
  set d3 : ℝ := ((P.N_buf : ℝ) ^ k.1) ^ M.size
  set d4 : ℝ := (L.X : ℝ) ^ k₂
  have hd1 : d1 ≠ 0 := by dsimp [d1]; have := P.T_tag_pos; positivity
  have hd2 : d2 ≠ 0 := by dsimp [d2]; positivity
  have hd3 : d3 ≠ 0 := by dsimp [d3]; have := P.N_buf_bounds.1; positivity
  have hd4 : d4 ≠ 0 := by dsimp [d4]; have := L.hX; positivity
  set nSig := ∏ ℓ : Fin P.lSig, ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
    ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) ^ M.size
  set nBuf := ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
    ∀ y, wordCount u y = cBuf y)).card : ℝ) ^ M.size
  field_simp [hd1, hd2, hd3, hd4]

private lemma permTest_type_set_feasible_and_card (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ)
    (cSig : Fin (compilerParamsOf T D r0 rt).lSig → Fin (compilerParamsOf T D r0 rt).q → ℕ)
    (hcSig : ∀ ℓ, ∑ e, cSig ℓ e = k.1)
    (cBuf : Fin (compilerParamsOf T D r0 rt).N_buf → ℕ) (hcBuf : ∑ y, cBuf y = k.1)
    (hbudget :
      let P := compilerParamsOf T D r0 rt
      let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
        ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e
      let dB_type : ℝ := ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y
      ((k.1 * M.size + k₂ : ℕ) : ℝ) * (rt : ℝ) ≤
        ((k.1 * M.size : ℕ) : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
          dS_type - dB_type - (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ)))) :
    let P := compilerParamsOf T D r0 rt
    let L := permTestToLossTable T D r0 rt
    let b : ℕ+ := ⟨k.1 * M.size + k₂, Nat.add_pos_left (Nat.mul_pos k.2 M.hSize) k₂⟩
    ∃ B : Finset (Word L.X b.1), B.Nonempty ∧
      (∃ dec : JDecoder L b.1, IsJFeasible L b D B dec) ∧
      ((B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) =
        (∏ ℓ : Fin P.lSig,
          (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
            ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size) *
        (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ)) ^ M.size := by
  classical
  intro P L b
  have hP_exact := compilerParamsOf_exact (T := T) hD0 hD1 hr0 hrt1 hrt2
  have hX := permTestToLossTable_X T D r0 rt
  have hQ := permTestToLossTable_Q T D r0 rt
  have hA := permTestToLossTable_A T D r0 rt
  exact permTest_type_set_feasible_and_card_aux T hD0 hD1 hr0 hrt1 hrt2 P L hP_exact
    rfl rfl rfl hX hQ hA
    (fun x q a => permTestToLossTable_c_eq T D r0 rt rfl hX hQ hA x q a)
    M k k₂ cSig hcSig cBuf hcBuf hbudget

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hsq_pos
  have hlog2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ x), Real.log_pow]
    ring
  linarith only [h1, hlog2]

private lemma exists_rounded_gibbs_types (P : CompilerParams)
    (hsig : (∀ ℓ, IsProbDist (gibbsSigProb P ℓ) ∧ ∀ e, 0 < gibbsSigProb P ℓ e) ∧
      (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) < 1 ∧
      (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) = log2 (P.Z_num : ℝ) - (P.Sa : ℝ))
    (hbuf : IsProbDist (gibbsBufProb P) ∧ (∀ y, 0 < gibbsBufProb P y) ∧
      (∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y) < 1 ∧
      log2 (gibbsBufZ P) = (1 + (P.Sa : ℝ) - (P.h : ℝ)) +
        log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k₁ : ℕ+) (cSig₀ : Fin P.lSig → Fin P.q → ℕ) (cBuf₀ : Fin P.N_buf → ℕ),
      (∀ ℓ, ∑ e, cSig₀ ℓ e = k₁.1) ∧ (∑ y, cBuf₀ y = k₁.1) ∧
      (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
        ((cSig₀ ℓ e : ℝ) / (k₁.1 : ℝ)) * gibbsSigCost P ℓ e) ≤
        ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e ∧
      (∑ y : Fin P.N_buf, ((cBuf₀ y : ℝ) / (k₁.1 : ℝ)) * gibbsBufCost P y) ≤
        ∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y ∧
      (∑ ℓ : Fin P.lSig,
        klDiv (fun e => (cSig₀ ℓ e : ℝ) / (k₁.1 : ℝ)) (gibbsSigProb P ℓ)) +
        klDiv (fun y => (cBuf₀ y : ℝ) / (k₁.1 : ℝ)) (gibbsBufProb P) ≤ δ := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  let e0 : Fin P.q := ⟨0, hq_pos⟩
  let b0 : Fin P.N_buf := ⟨0, hN_pos⟩
  obtain ⟨eMin, _, heMin⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hq_pos)
    (fun e : Fin P.q => Finset.univ.inf' (fin_univ_nonempty P.lSig_pos)
      (fun ℓ : Fin P.lSig => gibbsSigProb P ℓ e))
  let p_sig_min : ℝ := Finset.univ.inf' (fin_univ_nonempty P.lSig_pos)
    (fun ℓ : Fin P.lSig => gibbsSigProb P ℓ eMin)
  have hp_sig_min_pos : 0 < p_sig_min := by
    dsimp [p_sig_min]
    obtain ⟨ℓ0, _, hℓ0⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty P.lSig_pos)
      (fun ℓ : Fin P.lSig => gibbsSigProb P ℓ eMin)
    rw [hℓ0]; exact (hsig.1 ℓ0).2 eMin
  have hp_sig_ge : ∀ ℓ e, p_sig_min ≤ gibbsSigProb P ℓ e := fun ℓ e => by
    have h1 := Finset.inf'_le (fun e' : Fin P.q => Finset.univ.inf' (fin_univ_nonempty P.lSig_pos)
      (fun ℓ' : Fin P.lSig => gibbsSigProb P ℓ' e')) (Finset.mem_univ e)
    have h2 := Finset.inf'_le (fun ℓ' : Fin P.lSig => gibbsSigProb P ℓ' e) (Finset.mem_univ ℓ)
    dsimp [p_sig_min]
    linarith only [h1, h2, heMin]
  obtain ⟨yMin, _, hyMin⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hN_pos)
    (gibbsBufProb P)
  let p_buf_min : ℝ := gibbsBufProb P yMin
  have hp_buf_min_pos : 0 < p_buf_min := hbuf.2.1 yMin
  have hp_buf_ge : ∀ y, p_buf_min ≤ gibbsBufProb P y := fun y => by
    dsimp [p_buf_min]; rw [← hyMin]
    exact Finset.inf'_le (gibbsBufProb P) (Finset.mem_univ y)
  let C_kl : ℝ := ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min +
    (P.N_buf : ℝ) ^ 3 / p_buf_min) / Real.log 2
  let k₁_nat : ℕ := Nat.ceil (C_kl / δ) + 1
  let k₁ : ℕ+ := ⟨k₁_nat, Nat.succ_pos _⟩
  have hk₁_ge : C_kl ≤ (k₁.1 : ℝ) * δ := by
    have h1 : C_kl / δ ≤ (k₁.1 : ℝ) := by
      dsimp [k₁, k₁_nat]; push_cast; linarith [Nat.le_ceil (C_kl / δ)]
    exact (div_le_iff₀ hδ).mp h1
  let cSig₀ : Fin P.lSig → Fin P.q → ℕ := fun ℓ e =>
    if e.1 = 0 then k₁.1 - ∑ e' ∈ Finset.univ.erase e0,
      Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e')
    else Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e)
  let cBuf₀ : Fin P.N_buf → ℕ := fun y =>
    if y.1 = 0 then k₁.1 - ∑ y' ∈ Finset.univ.erase b0,
      Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y')
    else Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y)
  have hcSig₀_le : ∀ ℓ (e : Fin P.q), e ≠ e0 →
      (cSig₀ ℓ e : ℝ) ≤ (k₁.1 : ℝ) * gibbsSigProb P ℓ e := fun ℓ e hne => by
    have hne0 : e.1 ≠ 0 := fun h => hne (Fin.ext h)
    dsimp [cSig₀]; simp only [hne0, ↓reduceIte]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ((hsig.1 ℓ).1.1 e))
  have hcSig₀_sum_erase : ∀ ℓ : Fin P.lSig,
      ∑ e' ∈ Finset.univ.erase e0, Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') ≤ k₁.1 := by
    intro ℓ
    have h1 : ((∑ e' ∈ Finset.univ.erase e0,
        Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ e' ∈ Finset.univ.erase e0, (k₁.1 : ℝ) * gibbsSigProb P ℓ e' :=
          Finset.sum_le_sum (fun e' _ =>
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ((hsig.1 ℓ).1.1 e')))
        _ ≤ ∑ e' : Fin P.q, (k₁.1 : ℝ) * gibbsSigProb P ℓ e' :=
          Finset.sum_le_univ_sum_of_nonneg (fun e' =>
            mul_nonneg (Nat.cast_nonneg _) ((hsig.1 ℓ).1.1 e'))
        _ = (k₁.1 : ℝ) := by rw [← Finset.mul_sum, (hsig.1 ℓ).1.2, mul_one]
    exact_mod_cast h1
  have hcSig₀_sum : ∀ ℓ, ∑ e, cSig₀ ℓ e = k₁.1 := by
    intro ℓ
    rw [← Finset.add_sum_erase Finset.univ (cSig₀ ℓ) (Finset.mem_univ e0)]
    have h0 : cSig₀ ℓ e0 = k₁.1 - ∑ e' ∈ Finset.univ.erase e0,
        Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') := by simp [cSig₀, e0]
    have hrest : ∑ e' ∈ Finset.univ.erase e0, cSig₀ ℓ e' =
        ∑ e' ∈ Finset.univ.erase e0, Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') := by
      refine Finset.sum_congr rfl (fun e' he' => ?_)
      have hne : e'.1 ≠ 0 := fun h => (Finset.mem_erase.mp he').1 (Fin.ext h)
      simp [cSig₀, hne]
    rw [h0, hrest, Nat.sub_add_cancel (hcSig₀_sum_erase ℓ)]
  have hcBuf₀_le : ∀ y : Fin P.N_buf, y ≠ b0 →
      (cBuf₀ y : ℝ) ≤ (k₁.1 : ℝ) * gibbsBufProb P y := fun y hne => by
    have hne0 : y.1 ≠ 0 := fun h => hne (Fin.ext h)
    dsimp [cBuf₀]; simp only [hne0, ↓reduceIte]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hbuf.1.1 y))
  have hcBuf₀_sum_erase :
      ∑ y' ∈ Finset.univ.erase b0, Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') ≤ k₁.1 := by
    have h1 : ((∑ y' ∈ Finset.univ.erase b0,
        Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ y' ∈ Finset.univ.erase b0, (k₁.1 : ℝ) * gibbsBufProb P y' :=
          Finset.sum_le_sum (fun y' _ =>
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hbuf.1.1 y')))
        _ ≤ ∑ y' : Fin P.N_buf, (k₁.1 : ℝ) * gibbsBufProb P y' :=
          Finset.sum_le_univ_sum_of_nonneg (fun y' => mul_nonneg (Nat.cast_nonneg _) (hbuf.1.1 y'))
        _ = (k₁.1 : ℝ) := by rw [← Finset.mul_sum, hbuf.1.2, mul_one]
    exact_mod_cast h1
  have hcBuf₀_sum : ∑ y, cBuf₀ y = k₁.1 := by
    rw [← Finset.add_sum_erase Finset.univ cBuf₀ (Finset.mem_univ b0)]
    have h0 : cBuf₀ b0 = k₁.1 - ∑ y' ∈ Finset.univ.erase b0,
        Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') := by simp [cBuf₀, b0]
    have hrest : ∑ y' ∈ Finset.univ.erase b0, cBuf₀ y' =
        ∑ y' ∈ Finset.univ.erase b0, Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') := by
      refine Finset.sum_congr rfl (fun y' hy' => ?_)
      have hne : y'.1 ≠ 0 := fun h => (Finset.mem_erase.mp hy').1 (Fin.ext h)
      simp [cBuf₀, hne]
    rw [h0, hrest, Nat.sub_add_cancel hcBuf₀_sum_erase]
  let tSig₀ : Fin P.lSig → Fin P.q → ℝ := fun ℓ e => (cSig₀ ℓ e : ℝ) / (k₁.1 : ℝ)
  let tBuf₀ : Fin P.N_buf → ℝ := fun y => (cBuf₀ y : ℝ) / (k₁.1 : ℝ)
  have htSig₀_prob : ∀ ℓ, IsProbDist (tSig₀ ℓ) := fun ℓ =>
    ⟨fun e => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tSig₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcSig₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  have htBuf₀_prob : IsProbDist tBuf₀ :=
    ⟨fun y => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tBuf₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcBuf₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  have hk₁_pos : (0 : ℝ) < (k₁.1 : ℝ) := Nat.cast_pos.mpr k₁.2
  have hdS_le : (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e) ≤
      ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e := by
    refine Finset.sum_le_sum (fun ℓ _ => Finset.sum_le_sum (fun e _ => ?_))
    by_cases he : e = e0
    · subst he; simp [gibbsSigCost, e0]
    · have hle : tSig₀ ℓ e ≤ gibbsSigProb P ℓ e :=
        (div_le_iff₀ hk₁_pos).mpr (by rw [mul_comm]; exact hcSig₀_le ℓ e he)
      exact mul_le_mul_of_nonneg_right hle (by unfold gibbsSigCost; split_ifs <;> positivity)
  have hdB_le : (∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y) ≤
      ∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    by_cases hy : y = b0
    · subst hy
      have hbc : gibbsBufCost P b0 = 0 := by
        unfold gibbsBufCost bufCostQ b0
        have hN0_pos : 0 < P.N0 := by have := P.N_buf_bounds.2.2; unfold CompilerParams.N0; omega
        simp [hN0_pos]
      rw [hbc, mul_zero, mul_zero]
    · have hle : tBuf₀ y ≤ gibbsBufProb P y :=
        (div_le_iff₀ hk₁_pos).mpr (by rw [mul_comm]; exact hcBuf₀_le y hy)
      exact mul_le_mul_of_nonneg_right hle (by unfold gibbsBufCost bufCostQ; split_ifs <;>
        positivity)
  have hdiff_sig : ∀ ℓ e, |tSig₀ ℓ e - gibbsSigProb P ℓ e| ≤ (P.q : ℝ) / (k₁.1 : ℝ) := by
    intro ℓ e
    have hpt : ∀ e' ≠ e0, |tSig₀ ℓ e' - gibbsSigProb P ℓ e'| ≤ 1 / (k₁.1 : ℝ) := by
      intro e' he'
      have hne0 : e'.1 ≠ 0 := fun h => he' (Fin.ext h)
      have h1 : (cSig₀ ℓ e' : ℝ) ≤ (k₁.1 : ℝ) * gibbsSigProb P ℓ e' := hcSig₀_le ℓ e' he'
      have h2 : (k₁.1 : ℝ) * gibbsSigProb P ℓ e' - 1 < (cSig₀ ℓ e' : ℝ) := by
        dsimp [cSig₀]; simp only [hne0, ↓reduceIte]
        linarith [Nat.lt_floor_add_one ((k₁.1 : ℝ) * gibbsSigProb P ℓ e')]
      rw [abs_le]; constructor
      · have hlt := div_lt_div_of_pos_right h2 hk₁_pos
        rw [sub_div, mul_div_cancel_left₀ _ hk₁_pos.ne'] at hlt
        dsimp only [tSig₀]; linarith only [hlt]
      · have hle := div_le_div_of_nonneg_right h1 hk₁_pos.le
        rw [mul_div_cancel_left₀ _ hk₁_pos.ne'] at hle
        have hpos : (0 : ℝ) < 1 / (k₁.1 : ℝ) := div_pos one_pos hk₁_pos
        dsimp only [tSig₀]; linarith only [hle, hpos]
    by_cases he : e = e0
    · subst he
      have hsum0 : tSig₀ ℓ e0 - gibbsSigProb P ℓ e0 =
          - ∑ e' ∈ Finset.univ.erase e0, (tSig₀ ℓ e' - gibbsSigProb P ℓ e') := by
        have htot : ∑ e' : Fin P.q, (tSig₀ ℓ e' - gibbsSigProb P ℓ e') = 0 := by
          rw [Finset.sum_sub_distrib, (htSig₀_prob ℓ).2, (hsig.1 ℓ).1.2, sub_self]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)] at htot
        linarith only [htot]
      rw [hsum0, abs_neg]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ e' ∈ Finset.univ.erase e0, |tSig₀ ℓ e' - gibbsSigProb P ℓ e'|
            ≤ ∑ _e' ∈ Finset.univ.erase e0, (1 / (k₁.1 : ℝ)) :=
              Finset.sum_le_sum (fun e' he' => hpt e' (Finset.mem_erase.mp he').1)
        _ = ((P.q - 1 : ℕ) : ℝ) / (k₁.1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0),
                Finset.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ (P.q : ℝ) / (k₁.1 : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
              exact_mod_cast Nat.sub_le P.q 1
    · refine le_trans (hpt e he) ?_
      refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
      exact_mod_cast (by omega : 1 ≤ P.q)
  have hdiff_buf : ∀ y, |tBuf₀ y - gibbsBufProb P y| ≤ (P.N_buf : ℝ) / (k₁.1 : ℝ) := by
    intro y
    have hpt : ∀ y' ≠ b0, |tBuf₀ y' - gibbsBufProb P y'| ≤ 1 / (k₁.1 : ℝ) := by
      intro y' hy'
      have hne0 : y'.1 ≠ 0 := fun h => hy' (Fin.ext h)
      have h1 : (cBuf₀ y' : ℝ) ≤ (k₁.1 : ℝ) * gibbsBufProb P y' := hcBuf₀_le y' hy'
      have h2 : (k₁.1 : ℝ) * gibbsBufProb P y' - 1 < (cBuf₀ y' : ℝ) := by
        dsimp [cBuf₀]; simp only [hne0, ↓reduceIte]
        linarith [Nat.lt_floor_add_one ((k₁.1 : ℝ) * gibbsBufProb P y')]
      rw [abs_le]; constructor
      · have hlt := div_lt_div_of_pos_right h2 hk₁_pos
        rw [sub_div, mul_div_cancel_left₀ _ hk₁_pos.ne'] at hlt
        dsimp only [tBuf₀]; linarith only [hlt]
      · have hle := div_le_div_of_nonneg_right h1 hk₁_pos.le
        rw [mul_div_cancel_left₀ _ hk₁_pos.ne'] at hle
        have hpos : (0 : ℝ) < 1 / (k₁.1 : ℝ) := div_pos one_pos hk₁_pos
        dsimp only [tBuf₀]; linarith only [hle, hpos]
    by_cases hy : y = b0
    · subst hy
      have hsum0 : tBuf₀ b0 - gibbsBufProb P b0 =
          - ∑ y' ∈ Finset.univ.erase b0, (tBuf₀ y' - gibbsBufProb P y') := by
        have htot : ∑ y' : Fin P.N_buf, (tBuf₀ y' - gibbsBufProb P y') = 0 := by
          rw [Finset.sum_sub_distrib, htBuf₀_prob.2, hbuf.1.2, sub_self]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)] at htot
        linarith only [htot]
      rw [hsum0, abs_neg]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ y' ∈ Finset.univ.erase b0, |tBuf₀ y' - gibbsBufProb P y'|
            ≤ ∑ _y' ∈ Finset.univ.erase b0, (1 / (k₁.1 : ℝ)) :=
              Finset.sum_le_sum (fun y' hy' => hpt y' (Finset.mem_erase.mp hy').1)
        _ = ((P.N_buf - 1 : ℕ) : ℝ) / (k₁.1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b0),
                Finset.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ (P.N_buf : ℝ) / (k₁.1 : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
              exact_mod_cast Nat.sub_le P.N_buf 1
    · refine le_trans (hpt y hy) ?_
      refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
      exact_mod_cast hN_pos
  have hk1_ge1 : (1 : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k₁.2
  have hk_sq : (k₁.1 : ℝ) ≤ (k₁.1 : ℝ) ^ 2 := by
    calc
      (k₁.1 : ℝ) = (k₁.1 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k₁.1 : ℝ) * (k₁.1 : ℝ) := mul_le_mul_of_nonneg_left hk1_ge1 hk₁_pos.le
      _ = (k₁.1 : ℝ) ^ 2 := (sq _).symm
  have hks : (∑ ℓ : Fin P.lSig, klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ)) ≤
      ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min) / ((k₁.1 : ℝ) * Real.log 2) := by
    have hnum_nn : 0 ≤ (P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 3))
        hp_sig_min_pos.le
    calc
      (∑ ℓ : Fin P.lSig, klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ)) ≤ ∑ ℓ : Fin P.lSig,
          (∑ e : Fin P.q, (tSig₀ ℓ e - gibbsSigProb P ℓ e) ^ 2 / gibbsSigProb P ℓ e) /
            Real.log 2 := Finset.sum_le_sum (fun ℓ _ =>
              klDiv_le_chiSq (htSig₀_prob ℓ) (hsig.1 ℓ).1 (hsig.1 ℓ).2)
      _ ≤ ∑ ℓ : Fin P.lSig,
          (∑ _e : Fin P.q, ((P.q : ℝ) / (k₁.1 : ℝ)) ^ 2 / p_sig_min) / Real.log 2 := by
            refine Finset.sum_le_sum (fun ℓ _ => div_le_div_of_nonneg_right
              (Finset.sum_le_sum (fun e _ => ?_)) log_two_pos.le)
            have hsq : (tSig₀ ℓ e - gibbsSigProb P ℓ e) ^ 2 ≤ ((P.q : ℝ) / (k₁.1 : ℝ)) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_sig ℓ e) 2
            exact div_le_div₀ (by positivity) hsq hp_sig_min_pos (hp_sig_ge ℓ e)
      _ = ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min) / ((k₁.1 : ℝ) ^ 2 * Real.log 2) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min) / ((k₁.1 : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_left hnum_nn (mul_pos hk₁_pos log_two_pos)
              (mul_le_mul_of_nonneg_right hk_sq log_two_pos.le)
  have hkb : klDiv tBuf₀ (gibbsBufProb P) ≤
      ((P.N_buf : ℝ) ^ 3 / p_buf_min) / ((k₁.1 : ℝ) * Real.log 2) := by
    have hnum_nn : 0 ≤ (P.N_buf : ℝ) ^ 3 / p_buf_min :=
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hp_buf_min_pos.le
    calc
      klDiv tBuf₀ (gibbsBufProb P) ≤ (∑ y : Fin P.N_buf,
          (tBuf₀ y - gibbsBufProb P y) ^ 2 / gibbsBufProb P y) / Real.log 2 :=
        klDiv_le_chiSq htBuf₀_prob hbuf.1 hbuf.2.1
      _ ≤ (∑ _y : Fin P.N_buf, ((P.N_buf : ℝ) / (k₁.1 : ℝ)) ^ 2 / p_buf_min) / Real.log 2 := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => ?_)) log_two_pos.le
            have hsq : (tBuf₀ y - gibbsBufProb P y) ^ 2 ≤ ((P.N_buf : ℝ) / (k₁.1 : ℝ)) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_buf y) 2
            exact div_le_div₀ (by positivity) hsq hp_buf_min_pos (hp_buf_ge y)
      _ = ((P.N_buf : ℝ) ^ 3 / p_buf_min) / ((k₁.1 : ℝ) ^ 2 * Real.log 2) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((P.N_buf : ℝ) ^ 3 / p_buf_min) / ((k₁.1 : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_left hnum_nn (mul_pos hk₁_pos log_two_pos)
              (mul_le_mul_of_nonneg_right hk_sq log_two_pos.le)
  have hsum_div : (∑ ℓ : Fin P.lSig, klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ)) +
      klDiv tBuf₀ (gibbsBufProb P) ≤ C_kl / (k₁.1 : ℝ) := by
    have heq : C_kl / (k₁.1 : ℝ) =
        ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min) / ((k₁.1 : ℝ) * Real.log 2) +
        ((P.N_buf : ℝ) ^ 3 / p_buf_min) / ((k₁.1 : ℝ) * Real.log 2) := by
      dsimp [C_kl]; ring
    linarith only [hks, hkb, heq]
  exact ⟨k₁, cSig₀, cBuf₀, hcSig₀_sum, hcBuf₀_sum, hdS_le, hdB_le,
    le_trans hsum_div ((div_le_iff₀ hk₁_pos).mpr (by rw [mul_comm]; exact hk₁_ge))⟩

private lemma gibbs_type_card_ratio_lb (P : CompilerParams)
    (hsig_Z : (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) = log2 (P.Z_num : ℝ) - (P.Sa : ℝ))
    (hbuf_Z : log2 (gibbsBufZ P) = (1 + (P.Sa : ℝ) - (P.h : ℝ)) +
      log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ))
    (M_size : ℕ) (k m₁ k₁ : ℕ+) (hk : k.1 = m₁.1 * k₁.1)
    (cSig₀ : Fin P.lSig → Fin P.q → ℕ) (hcSig₀_sum : ∀ ℓ, ∑ e, cSig₀ ℓ e = k₁.1)
    (cBuf₀ : Fin P.N_buf → ℕ) (hcBuf₀_sum : ∑ y, cBuf₀ y = k₁.1)
    (cSig : Fin P.lSig → Fin P.q → ℕ) (hcSig_mul : ∀ ℓ e, cSig ℓ e = m₁.1 * cSig₀ ℓ e)
    (hcSig_sum : ∀ ℓ, ∑ e, cSig ℓ e = k.1)
    (cBuf : Fin P.N_buf → ℕ) (hcBuf_mul : ∀ y, cBuf y = m₁.1 * cBuf₀ y)
    (hcBuf_sum : ∑ y, cBuf y = k.1) :
    let tSig₀ : Fin P.lSig → Fin P.q → ℝ := fun ℓ e => (cSig₀ ℓ e : ℝ) / (k₁.1 : ℝ)
    let tBuf₀ : Fin P.N_buf → ℝ := fun y => (cBuf₀ y : ℝ) / (k₁.1 : ℝ)
    let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e
    let dB_type : ℝ := ∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y
    let kl_sig : ℝ := ∑ ℓ : Fin P.lSig, klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ)
    let kl_buf : ℝ := klDiv tBuf₀ (gibbsBufProb P)
    let r_type : ℝ := (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 - (dS_type + dB_type)
    let C_dim : ℝ := (M_size : ℝ) * ((P.lSig : ℝ) * (P.q : ℝ) + (P.N_buf : ℝ))
    ((k.1 + 1 : ℝ) ^ (-C_dim)) *
      (2 : ℝ) ^ (-((k.1 * M_size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) ≤
    (∏ ℓ : Fin P.lSig,
      (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M_size) *
    (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
      ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ)) ^ M_size := by
  intro tSig₀ tBuf₀ dS_type dB_type kl_sig kl_buf r_type C_dim
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have : Nonempty (Fin P.q) := ⟨⟨0, hq_pos⟩⟩
  have : Nonempty (Fin P.N_buf) := ⟨⟨0, hN_pos⟩⟩
  have htSig₀_prob : ∀ ℓ, IsProbDist (tSig₀ ℓ) := fun ℓ =>
    ⟨fun e => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tSig₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcSig₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  have htBuf₀_prob : IsProbDist tBuf₀ :=
    ⟨fun y => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tBuf₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcBuf₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  have hsig_lb : ∀ ℓ : Fin P.lSig,
      ((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) * (2 : ℝ) ^ ((k.1 : ℝ) * shannonEntropy (tSig₀ ℓ)) ≤
      ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card :
        ℝ) := fun ℓ =>
    method_of_types_card_lb_fin k.2 (cSig ℓ) (hcSig_sum ℓ) (tSig₀ ℓ) (fun e => by
      dsimp only [tSig₀]; rw [hcSig_mul, hk]
      have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm1_ne])
  have hbuf_lb :
      ((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) * (2 : ℝ) ^ ((k.1 : ℝ) * shannonEntropy tBuf₀) ≤
      ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card : ℝ) :=
    method_of_types_card_lb_fin k.2 cBuf hcBuf_sum tBuf₀ (fun y => by
      dsimp only [tBuf₀]; rw [hcBuf_mul, hk]
      have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm1_ne])
  have hq_pow_eq : ((P.q ^ k.1 : ℕ) : ℝ) = (2 : ℝ) ^ ((k.1 : ℝ) * (P.kPow : ℝ)) := by
    have hq_def : P.q = 2 ^ P.kPow := rfl
    rw [hq_def, ← pow_mul, mul_comm P.kPow k.1, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast (2 : ℝ) (k.1 * P.kPow), Nat.cast_mul]
  have hN_pow_eq : ((P.N_buf ^ k.1 : ℕ) : ℝ) = (2 : ℝ) ^ ((k.1 : ℝ) * log2 (P.N_buf : ℝ)) := by
    have hN_posR : (0 : ℝ) < (P.N_buf : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [Nat.cast_pow, ← Real.rpow_natCast (P.N_buf : ℝ) k.1]
    have hid : (P.N_buf : ℝ) = (2 : ℝ) ^ log2 (P.N_buf : ℝ) := by
      unfold log2
      rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log hN_posR]
    conv_lhs => rw [hid, ← Real.rpow_mul zero_le_two, mul_comm (log2 (P.N_buf : ℝ)) (k.1 : ℝ)]
  have hsig_div : ∀ ℓ : Fin P.lSig,
      ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.q : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) ≤
      (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card :
        ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M_size := fun ℓ => by
    have h1 : ((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) *
        (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) ≤
        ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
          ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ) := by
      rw [hq_pow_eq, mul_sub, Real.rpow_sub zero_lt_two, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hsig_lb ℓ) (Real.rpow_pos_of_pos zero_lt_two _).le
    have hpow := pow_le_pow_left₀ (by positivity) h1 M_size
    have hlhs : (((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) *
        (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) ^ M_size =
        ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.q : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) := by
      rw [mul_pow, ← Real.rpow_natCast ((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) M_size,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _) M_size,
        ← Real.rpow_mul zero_le_two,
        show -(P.q : ℝ) * (M_size : ℝ) = -((M_size : ℝ) * (P.q : ℝ)) from by ring,
        show (k.1 : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)) * (M_size : ℝ) =
          ((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)) from by
          push_cast; ring]
    rwa [hlhs] at hpow
  have hbuf_div :
      ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.N_buf : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) ≤
      (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ)) ^ M_size := by
    have h1 : ((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) *
        (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) ≤
        ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ) := by
      rw [hN_pow_eq, mul_sub, Real.rpow_sub zero_lt_two, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbuf_lb (Real.rpow_pos_of_pos zero_lt_two _).le
    have hpow := pow_le_pow_left₀ (by positivity) h1 M_size
    have hlhs : (((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) *
        (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)))) ^ M_size =
        ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.N_buf : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) *
          (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) := by
      rw [mul_pow, ← Real.rpow_natCast ((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) M_size,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _) M_size,
        ← Real.rpow_mul zero_le_two,
        show -(P.N_buf : ℝ) * (M_size : ℝ) = -((M_size : ℝ) * (P.N_buf : ℝ)) from by ring,
        show (k.1 : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)) * (M_size : ℝ) =
          ((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)) from by
          push_cast; ring]
    rwa [hlhs] at hpow
  have hprod_sig_lb :
      ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) *
          (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) ≤
      ∏ ℓ : Fin P.lSig,
        (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card :
          ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M_size := by
    calc
      _ = ∏ ℓ : Fin P.lSig, (((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.q : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← Real.rpow_natCast ((k.1 + 1 : ℝ) ^ _) P.lSig, ← Real.rpow_mul (by positivity)]
        have h2p : ∏ ℓ : Fin P.lSig,
            (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) =
            (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) *
              ∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) := by
          clear hsig_div hbuf_div
          rw [Finset.mul_sum]
          induction (Finset.univ : Finset (Fin P.lSig)) using Finset.induction with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.prod_insert hx, Finset.sum_insert hx, Real.rpow_add zero_lt_two, ih]
        rw [h2p, show -((M_size : ℝ) * (P.q : ℝ)) * (P.lSig : ℝ) =
          -((M_size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)) from by ring]
      _ ≤ _ := Finset.prod_le_prod₀ (fun ℓ _ => by positivity) (fun ℓ _ => hsig_div ℓ)
  have hgibbs_sum_id :
      (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) +
        (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)) =
      -(r_type + kl_sig + kl_buf) := by
    have hsig_id : ∀ ℓ : Fin P.lSig, shannonEntropy (tSig₀ ℓ) =
        (∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e) + log2 (gibbsSigZ P ℓ) -
          klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ) := fun ℓ => by
      have hke := klDiv_gibbs_eq (gibbsSigCost P ℓ) (htSig₀_prob ℓ)
      change shannonEntropy (tSig₀ ℓ) - ∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e =
        log2 (gibbsSigZ P ℓ) - klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ) at hke
      linarith only [hke]
    have hbuf_id : shannonEntropy tBuf₀ =
        (∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y) + log2 (gibbsBufZ P) -
          klDiv tBuf₀ (gibbsBufProb P) := by
      have hke := klDiv_gibbs_eq (gibbsBufCost P) htBuf₀_prob
      change shannonEntropy tBuf₀ - ∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y =
        log2 (gibbsBufZ P) - klDiv tBuf₀ (gibbsBufProb P) at hke
      linarith only [hke]
    have hlogN : log2 (P.N_buf : ℝ) =
        log2 (P.Z_num : ℝ) + log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
      unfold CompilerParams.N_buf
      have hZ_posR : (0 : ℝ) < (P.Z_num : ℝ) := by
        exact_mod_cast lt_trans (by positivity) P.Z_num_bounds.1
      have h2H_gt1 : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
        have hH_ge : 34 ≤ P.H_buf := by
          have h1 := P.h_bounds.1
          have h2 : 32 ≤ P.s0 := by unfold CompilerParams.s0; omega
          unfold CompilerParams.H_buf; omega
        have h4 :
            4 ≤ 2 ^ P.H_buf := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_ge)
        exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num : 1 < 4) h4)
      rw [Nat.cast_mul]; unfold log2; rw [Real.log_mul hZ_posR.ne' h2H_gt1.ne', add_div]
    simp_rw [hsig_id]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hconst_k : ∑ _ℓ : Fin P.lSig, (P.kPow : ℝ) = (P.lSig : ℝ) * (P.kPow : ℝ) := by simp
    rw [hconst_k, hsig_Z, hbuf_id, hbuf_Z, hlogN]
    dsimp [dS_type, dB_type, kl_sig, kl_buf, r_type]
    ring
  have hmul_all := mul_le_mul hprod_sig_lb hbuf_div
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg zero_le_two _))
    (Finset.prod_nonneg (fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) _))
  have hlhs_eq :
      (((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) *
          (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))))) *
      (((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.N_buf : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)))) =
      ((k.1 + 1 : ℝ) ^ (-C_dim)) *
        (2 : ℝ) ^ (-((k.1 * M_size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
    have hk_pow : ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
        ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.N_buf : ℝ)))) = (k.1 + 1 : ℝ) ^ (-C_dim) := by
      rw [← Real.rpow_add (by positivity),
        show -((M_size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)) + -((M_size : ℝ) * (P.N_buf : ℝ)) =
          -C_dim from by dsimp [C_dim]; ring]
    have h2_pow : (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) *
          (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) *
        (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) =
        (2 : ℝ) ^ (-((k.1 * M_size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
      rw [← Real.rpow_add zero_lt_two, ← mul_add, hgibbs_sum_id,
        show ((k.1 * M_size : ℕ) : ℝ) * -(r_type + kl_sig + kl_buf) =
          -((k.1 * M_size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) from by ring]
    calc
      _ = (((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
            ((k.1 + 1 : ℝ) ^ (-((M_size : ℝ) * (P.N_buf : ℝ))))) *
          ((2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) *
            (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) *
            (2 : ℝ) ^ (((k.1 * M_size : ℕ) : ℝ) *
              (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)))) := by ring
      _ = _ := by rw [hk_pow, h2_pow]
  rw [hlhs_eq] at hmul_all
  exact hmul_all

private lemma permTest_completeness_core_aux (T : PermTest) (hval : testValue T = 1)
    {D r0 rt : ℚ} (hD0 : 0 < D) (_hD1 : D < 1) (hr0 : 0 < r0)
    (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (P : CompilerParams) (L : LossTable)
    (hP_exact : P.D = D ∧ P.r0 = r0 ∧ P.rt = rt)
    (hFeas : ∀ (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ)
      (cSig : Fin P.lSig → Fin P.q → ℕ), (∀ ℓ, ∑ e, cSig ℓ e = k.1) →
      ∀ (cBuf : Fin P.N_buf → ℕ), (∑ y, cBuf y = k.1) →
      (let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
          ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e
        let dB_type : ℝ := ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y
        ((k.1 * M.size + k₂ : ℕ) : ℝ) * (rt : ℝ) ≤
          ((k.1 * M.size : ℕ) : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
            dS_type - dB_type - (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ)))) →
      let b : ℕ+ := ⟨k.1 * M.size + k₂, Nat.add_pos_left (Nat.mul_pos k.2 M.hSize) k₂⟩
      ∃ B : Finset (Word L.X b.1), B.Nonempty ∧
        (∃ dec : JDecoder L b.1, IsJFeasible L b D B dec) ∧
        ((B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) =
          (∏ ℓ : Fin P.lSig,
            (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
              ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size) *
          (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
            ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ)) ^ M.size)
    (hOrbit : ∀ (b : ℕ+) (B : Finset (Word L.X b.1)), B.Nonempty →
      ∀ (dec : JDecoder L b.1), IsJFeasible L b D B dec →
      ∃ K : ℕ, 1 ≤ K ∧
        K ≤ Nat.ceil ((Real.log ((L.X ^ b.1 : ℕ) : ℝ) + 1) /
          ((B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ))) ∧
        HasJCoverSize L b D K) :
    R_J L D hD0.le ≤ (rt : ℝ) := by
  classical
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hsig := permTest_gibbs_sig_prop P
  have hbuf := permTest_gibbs_buf_prop P
  let d_s : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e
  let d_b : ℝ := ∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y
  have hds_nn : 0 ≤ d_s := Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun e _ =>
    mul_nonneg ((hsig.1 ℓ).1.1 e) (by unfold gibbsSigCost; split_ifs <;> positivity)))
  have hdb_nn : 0 ≤ d_b := Finset.sum_nonneg (fun y _ =>
    mul_nonneg (hbuf.1.1 y) (by unfold gibbsBufCost bufCostQ; split_ifs <;> positivity))
  have hds_lt1 : d_s < 1 := hsig.2.1
  have hdb_lt1 : d_b < 1 := hbuf.2.2.1
  let r_ideal : ℝ := (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 - (d_s + d_b)
  have hrt_pos : (0 : ℝ) < (rt : ℝ) := by
    have hr0R : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
    have hrt1R : (r0 : ℝ) / 2 ≤ (rt : ℝ) := by exact_mod_cast hrt1
    linarith only [hr0R, hrt1R]
  have hr_ideal_ge : (rt : ℝ) + 6 ≤ r_ideal := by
    have hbh := P.h_bounds.2.1
    have h1mD_le : (1 - (P.D : ℝ)) ≤ 1 := by
      have hD_nn : (0 : ℝ) ≤ (P.D : ℝ) := by rw [hP_exact.1]; exact_mod_cast hD0.le
      linarith only [hD_nn]
    have hh_nn : (0 : ℝ) ≤ (P.h : ℝ) := Nat.cast_nonneg _
    have hbhR : 2 * (P.q : ℝ) * (P.B : ℝ) + (P.s0 : ℝ) + (P.r0 : ℝ) + 5 ≤
        (1 - (P.D : ℝ)) * (P.h : ℝ) := by exact_mod_cast hbh
    have h1mD_le_h : (1 - (P.D : ℝ)) * (P.h : ℝ) ≤ (P.h : ℝ) :=
      mul_le_of_le_one_left hh_nn h1mD_le
    have hq_nn : (0 : ℝ) ≤ (P.q : ℝ) := Nat.cast_nonneg _
    have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
    have hs0_nn : (0 : ℝ) ≤ (P.s0 : ℝ) := Nat.cast_nonneg _
    have h2qB_nn : (0 : ℝ) ≤ 2 * (P.q : ℝ) * (P.B : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq_nn) hB_nn
    have hr0_le_h : (r0 : ℝ) + 5 ≤ (P.h : ℝ) := by
      rw [← hP_exact.2.1]
      linarith only [hbhR, h1mD_le_h, h2qB_nn, hs0_nn]
    have hrt_le_r0 : (rt : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hrt2
    have hlk_ge : (5 : ℝ) ≤ (P.lSig : ℝ) * (P.kPow : ℝ) := by
      have h1 : 1 ≤ P.lSig := P.lSig_pos
      have h2 : 5 ≤ P.kPow := P.five_le_kPow
      exact_mod_cast Nat.mul_le_mul h1 h2
    dsimp [r_ideal]
    linarith only [hds_lt1, hdb_lt1, hlk_ge, hr0_le_h, hrt_le_r0]
  refine le_of_forall_pos_le_add (fun δ_err hδ => ?_)
  have heps_pos : (0 : ℝ) < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  let α : ℝ := min (1 / (P.eps : ℝ))
    ((δ_err / 4) * (r_ideal - 1) / ((rt : ℝ) * (P.eps : ℝ)))
  have hri_gt1 : 0 < r_ideal - 1 := by linarith only [hrt_pos, hr_ideal_ge]
  have hα_pos : 0 < α := lt_min (div_pos one_pos heps_pos)
    (div_pos (mul_pos (div_pos hδ (by norm_num)) hri_gt1) (mul_pos hrt_pos heps_pos))
  have heps_α_le1 : (P.eps : ℝ) * α ≤ 1 := by
    have hmin : α ≤ 1 / (P.eps : ℝ) := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_left hmin heps_pos.le
    rwa [mul_div_cancel₀ _ heps_pos.ne'] at h1
  have heps_α_gap : (rt : ℝ) * ((P.eps : ℝ) * α) ≤ (δ_err / 4) * (r_ideal - 1) := by
    have hmin : α ≤ (δ_err / 4) * (r_ideal - 1) / ((rt : ℝ) * (P.eps : ℝ)) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hmin (mul_pos hrt_pos heps_pos).le
    have hrew : (rt : ℝ) * (P.eps : ℝ) *
        ((δ_err / 4) * (r_ideal - 1) / ((rt : ℝ) * (P.eps : ℝ))) = (δ_err / 4) * (r_ideal - 1) := by
      field_simp [hrt_pos.ne', heps_pos.ne']
    rw [hrew] at h1
    rwa [← mul_assoc]
  let S_acc : Set ℝ := { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) }
  have hS_ne : S_acc.Nonempty := by
    let M1 : FinitePermModel T := ⟨1, Nat.one_pos, fun _ => 1⟩
    exact ⟨(acceptanceFrac T M1 : ℝ), M1, rfl⟩
  have hS_lt : 1 - α < sSup S_acc := by
    change 1 - α < testValue T
    linarith only [hval, hα_pos]
  obtain ⟨vM, ⟨M, rfl⟩, hvM⟩ := exists_lt_of_lt_csSup hS_ne hS_lt
  let α_M : ℝ := 1 - (acceptanceFrac T M : ℝ)
  have hαM_nn : 0 ≤ α_M := by
    have hle1 : (acceptanceFrac T M : ℝ) ≤ 1 := by exact_mod_cast acceptanceFrac_le_one T M
    dsimp [α_M]; linarith only [hle1]
  have hαM_lt : α_M < α := by dsimp [α_M]; linarith only [hvM]
  obtain ⟨k₁, cSig₀, cBuf₀, hcSig₀_sum, hcBuf₀_sum, hdS_le, hdB_le, hkl_tot_le⟩ :=
    exists_rounded_gibbs_types P hsig hbuf (div_pos hδ (by norm_num : (0 : ℝ) < 4))
  let tSig₀ : Fin P.lSig → Fin P.q → ℝ := fun ℓ e => (cSig₀ ℓ e : ℝ) / (k₁.1 : ℝ)
  let tBuf₀ : Fin P.N_buf → ℝ := fun y => (cBuf₀ y : ℝ) / (k₁.1 : ℝ)
  have htSig₀_prob : ∀ ℓ, IsProbDist (tSig₀ ℓ) := fun ℓ =>
    ⟨fun e => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tSig₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcSig₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  have htBuf₀_prob : IsProbDist tBuf₀ :=
    ⟨fun y => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tBuf₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcBuf₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e
  let dB_type : ℝ := ∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y
  let kl_sig : ℝ := ∑ ℓ : Fin P.lSig, klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ)
  let kl_buf : ℝ := klDiv tBuf₀ (gibbsBufProb P)
  let r_type : ℝ := (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 - (dS_type + dB_type)
  let r_lo : ℝ := r_type - (P.eps : ℝ) * α_M
  have hr_type_ge : r_ideal ≤ r_type := by
    dsimp [r_type, r_ideal, dS_type, dB_type, d_s, d_b]
    linarith only [hdS_le, hdB_le]
  have heps_aM_le : (P.eps : ℝ) * α_M ≤ (P.eps : ℝ) * α :=
    mul_le_mul_of_nonneg_left hαM_lt.le heps_pos.le
  have heps_aM1 : (P.eps : ℝ) * α_M ≤ 1 := le_trans heps_aM_le heps_α_le1
  have heps_aM_nn : 0 ≤ (P.eps : ℝ) * α_M := mul_nonneg heps_pos.le hαM_nn
  have hr_lo_gt : (rt : ℝ) + 5 ≤ r_lo := by
    dsimp [r_lo]; linarith only [hr_ideal_ge, hr_type_ge, heps_aM1]
  have hr_lo_pos : 0 < r_lo := by linarith only [hrt_pos, hr_lo_gt]
  have hmain_rate_le : ((rt : ℝ) / r_lo) * (r_type + kl_sig + kl_buf) ≤ (rt : ℝ) + δ_err / 2 := by
    have hrt_le_rlo : (rt : ℝ) / r_lo ≤ 1 :=
      (div_le_one hr_lo_pos).mpr (by linarith only [hr_lo_gt])
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1
        (fun _ _ => (hsig.1 ℓ).2 _)))
      (klDiv_nonneg htBuf₀_prob hbuf.1 (fun _ _ => hbuf.2.1 _))
    have hkl_le : kl_sig + kl_buf ≤ δ_err / 4 := hkl_tot_le
    have hterm2 : ((rt : ℝ) / r_lo) * (kl_sig + kl_buf) ≤ δ_err / 4 :=
      le_trans (mul_le_mul_of_nonneg_right hrt_le_rlo hkl_nn) (by rw [one_mul]; exact hkl_le)
    have hterm1 : ((rt : ℝ) / r_lo) * r_type ≤ (rt : ℝ) + δ_err / 4 := by
      have hden_ge : r_ideal - 1 ≤ r_lo := by dsimp [r_lo]; linarith only [hr_type_ge, heps_aM1]
      have h1 : (rt : ℝ) * r_type - (rt : ℝ) * r_lo = (rt : ℝ) * ((P.eps : ℝ) * α_M) := by
        dsimp [r_lo]; ring
      have h2 : (rt : ℝ) * ((P.eps : ℝ) * α_M) ≤ (δ_err / 4) * r_lo := by
        calc
          (rt : ℝ) * ((P.eps : ℝ) * α_M) ≤ (rt : ℝ) * ((P.eps : ℝ) * α) :=
            mul_le_mul_of_nonneg_left heps_aM_le hrt_pos.le
          _ ≤ (δ_err / 4) * (r_ideal - 1) := heps_α_gap
          _ ≤ (δ_err / 4) * r_lo := mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have h3 : (rt : ℝ) * r_type ≤ ((rt : ℝ) + δ_err / 4) * r_lo := by
        rw [add_mul]; linarith only [h1, h2]
      calc
        ((rt : ℝ) / r_lo) * r_type = ((rt : ℝ) * r_type) / r_lo := by ring
        _ ≤ (((rt : ℝ) + δ_err / 4) * r_lo) / r_lo := div_le_div_of_nonneg_right h3 hr_lo_pos.le
        _ = (rt : ℝ) + δ_err / 4 := by field_simp [hr_lo_pos.ne']
    have hsplit : ((rt : ℝ) / r_lo) * (r_type + kl_sig + kl_buf) =
        ((rt : ℝ) / r_lo) * r_type + ((rt : ℝ) / r_lo) * (kl_sig + kl_buf) := by ring
    linarith only [hterm1, hterm2, hsplit]
  let C_dim : ℝ := (M.size : ℝ) * ((P.lSig : ℝ) * (P.q : ℝ) + (P.N_buf : ℝ))
  let C_log : ℝ := 2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2 +
    (r_type + kl_sig + kl_buf + 2)
  have hClog_pos : 0 < C_log := by
    have h1 : 0 ≤ Real.sqrt (Real.log (L.X : ℝ) + 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ C_dim := by positivity
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1
        (fun _ _ => (hsig.1 ℓ).2 _)))
      (klDiv_nonneg htBuf₀_prob hbuf.1 (fun _ _ => hbuf.2.1 _))
    have hrt_nn : 0 ≤ r_type := by dsimp [r_lo] at hr_lo_pos; linarith only [hr_lo_pos, heps_aM_nn]
    have hdiv_pos : 0 < 2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2 :=
      div_pos (by linarith only [h1, h2]) log_two_pos
    dsimp [C_log]; linarith only [hdiv_pos, hrt_nn, hkl_nn]
  let m₁_nat : ℕ := Nat.ceil ((C_log / (δ_err / 2)) ^ 2) + 1
  let m₁ : ℕ+ := ⟨m₁_nat, Nat.succ_pos _⟩
  let k : ℕ+ := ⟨m₁.1 * k₁.1, Nat.mul_pos m₁.2 k₁.2⟩
  let cSig : Fin P.lSig → Fin P.q → ℕ := fun ℓ e => m₁.1 * cSig₀ ℓ e
  let cBuf : Fin P.N_buf → ℕ := fun y => m₁.1 * cBuf₀ y
  have hcSig_sum : ∀ ℓ, ∑ e, cSig ℓ e = k.1 := fun ℓ => by
    dsimp [cSig, k]; rw [← Finset.mul_sum, hcSig₀_sum]
  have hcBuf_sum : ∑ y, cBuf y = k.1 := by
    dsimp [cBuf, k]; rw [← Finset.mul_sum, hcBuf₀_sum]
  have hdS_eq : (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
      ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) = dS_type := by
    refine Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun e _ => ?_))
    dsimp [cSig, k, dS_type, tSig₀]
    have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm1_ne]
  have hdB_eq : (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) = dB_type := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [cBuf, k, dB_type, tBuf₀]
    have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm1_ne]
  let k₂ : ℕ := Nat.floor (((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ))
  let b : ℕ+ := ⟨k.1 * M.size + k₂, Nat.add_pos_left (Nat.mul_pos k.2 M.hSize) k₂⟩
  have hbudget : ((k.1 * M.size + k₂ : ℕ) : ℝ) * (rt : ℝ) ≤
      ((k.1 * M.size : ℕ) : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
        (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) -
        (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) -
        (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) := by
    rw [hdS_eq, hdB_eq]
    have hk₂_le : (k₂ : ℝ) ≤ ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by linarith only [hr_lo_gt])) hrt_pos.le)
    have hmul : (k₂ : ℝ) * (rt : ℝ) ≤ ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) :=
      (le_div_iff₀ hrt_pos).mp hk₂_le
    rw [mul_sub] at hmul
    have hadd : ((k.1 * M.size : ℕ) : ℝ) * (rt : ℝ) + (k₂ : ℝ) * (rt : ℝ) ≤
        ((k.1 * M.size : ℕ) : ℝ) * r_lo := by linarith only [hmul]
    have hr_lo_eq : r_lo = (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
        dS_type - dB_type - (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ)) := by
      dsimp [r_lo, r_type, α_M]; ring
    have hb_cast : ((k.1 * M.size + k₂ : ℕ) : ℝ) = ((k.1 * M.size : ℕ) : ℝ) + (k₂ : ℝ) := by
      push_cast; rfl
    rw [← hr_lo_eq, hb_cast, add_mul]
    linarith only [hadd]
  obtain ⟨B₀, hB₀_ne, ⟨dec, hfeas⟩, hcard_ratio⟩ :=
    hFeas M k k₂ cSig hcSig_sum cBuf hcBuf_sum hbudget
  obtain ⟨K, hK1, hKle, hJcov⟩ := hOrbit b B₀ hB₀_ne dec hfeas
  have hKJ_le : (K_J L b D hD0.le : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast K_J_le_of_hasJCoverSize_ch4 hJcov
  have hratio_lb : ((k.1 + 1 : ℝ) ^ (-C_dim)) *
      (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) ≤
      (B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ) := by
    rw [hcard_ratio]
    exact gibbs_type_card_ratio_lb P hsig.2.2 hbuf.2.2.2 M.size k m₁ k₁ rfl
      cSig₀ hcSig₀_sum cBuf₀ hcBuf₀_sum cSig (fun _ _ => rfl) hcSig_sum
      cBuf (fun _ => rfl) hcBuf_sum
  have hK_upper : (K_J L b D hD0.le : ℝ) ≤
      ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) * (k.1 + 1 : ℝ) ^ C_dim *
        (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
    have hceil_le : (K : ℝ) ≤
        ((Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) / ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ))) + 1 := by
      have hc : (Nat.ceil ((Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) /
          ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ))) : ℝ) <
          (Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) /
            ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (add_nonneg
          (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_pow b.1 L.X L.hX))) zero_le_one)
          (div_nonneg (Nat.cast_nonneg B₀.card) (Nat.cast_nonneg (L.X ^ b.1))))
      have hc_le : (K : ℝ) ≤ (Nat.ceil ((Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) /
          ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ))) : ℝ) := by exact_mod_cast hKle
      linarith only [hc, hc_le]
    have hlog_X : Real.log (((L.X ^ b.1 : ℕ) : ℝ)) = (b.1 : ℝ) * Real.log (L.X : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hdiv_le : (Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) /
        ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) + 1 ≤
        ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) * (k.1 + 1 : ℝ) ^ C_dim *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
      have hl_pos : 0 < ((k.1 + 1 : ℝ) ^ (-C_dim)) *
          (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by positivity
      have hnum_nn : 0 ≤ (b.1 : ℝ) * Real.log (L.X : ℝ) + 1 :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast L.hX)))
          zero_le_one
      have hinv_eq : (((k.1 + 1 : ℝ) ^ (-C_dim)) *
          (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)))⁻¹ =
          (k.1 + 1 : ℝ) ^ C_dim *
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        rw [mul_inv, Real.rpow_neg (by positivity), inv_inv,
          show ((2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)))⁻¹ =
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) from by
            rw [show -((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) =
              -(((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) from by ring,
              Real.rpow_neg zero_le_two, inv_inv]]
      have h1 : ((b.1 : ℝ) * Real.log (L.X : ℝ) + 1) / ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) ≤
          ((b.1 : ℝ) * Real.log (L.X : ℝ) + 1) * (k.1 + 1 : ℝ) ^ C_dim *
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        rw [div_eq_mul_inv]
        calc
          _ ≤ ((b.1 : ℝ) * Real.log (L.X : ℝ) + 1) *
              (((k.1 + 1 : ℝ) ^ (-C_dim)) *
                (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hl_pos hratio_lb) hnum_nn
          _ = _ := by rw [hinv_eq, ← mul_assoc]
      have hprod_ge1 : 1 ≤ (k.1 + 1 : ℝ) ^ C_dim *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        have h1_c : 1 ≤ (k.1 + 1 : ℝ) ^ C_dim :=
          Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ k.1 from Nat.cast_nonneg _]) (by positivity)
        have h2_c : 1 ≤ (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
          have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
            (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1
              (fun _ _ => (hsig.1 ℓ).2 _)))
            (klDiv_nonneg htBuf₀_prob hbuf.1 (fun _ _ => hbuf.2.1 _))
          exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
            (by dsimp [r_lo] at hr_lo_pos; linarith only [hr_lo_pos, heps_aM_nn, hkl_nn]))
        nlinarith only [h1_c, h2_c]
      have hadd_eq : ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) * (k.1 + 1 : ℝ) ^ C_dim *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) =
          ((b.1 : ℝ) * Real.log (L.X : ℝ) + 1) * (k.1 + 1 : ℝ) ^ C_dim *
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) +
          (k.1 + 1 : ℝ) ^ C_dim *
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        ring
      rw [hlog_X, hadd_eq]
      linarith only [h1, hprod_ge1]
    exact le_trans hKJ_le (le_trans hceil_le hdiv_le)
  have hb_posR : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hRJ_le_b : R_J L D hD0.le ≤ log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ) := by
    have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J L b' D hD0.le : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by rintro _ ⟨b', rfl⟩; exact div_nonneg (log2_nonneg
        (by exact_mod_cast K_J_ge_one L b' D hD0.le)) (Nat.cast_nonneg _)⟩
    exact ciInf_le hbdd b
  have hKJ_pos : (0 : ℝ) < (K_J L b D hD0.le : ℝ) := by exact_mod_cast K_J_ge_one L b D hD0.le
  have hlogK_le : log2 (K_J L b D hD0.le : ℝ) ≤
      ((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) +
        (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
          Real.log 2 := by
    have h1 := log2_le_log2 hKJ_pos hK_upper
    have hpos1 : 0 < (b.1 : ℝ) * Real.log (L.X : ℝ) + 2 := by
      have hLX_ge1 : (1 : ℝ) ≤ (L.X : ℝ) := by exact_mod_cast L.hX
      linarith [mul_nonneg hb_posR.le (Real.log_nonneg hLX_ge1)]
    have hpos2 : 0 < (k.1 + 1 : ℝ) ^ C_dim := Real.rpow_pos_of_pos (by positivity) _
    have hpos3 : 0 < (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    unfold log2 at h1 ⊢
    rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
      Real.log_rpow (by positivity : (0 : ℝ) < k.1 + 1), Real.log_rpow zero_lt_two] at h1
    have hrew : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ) +
        ((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) * Real.log 2) / Real.log 2 =
        ((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) +
          (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
            Real.log 2 := by
      field [log_two_pos.ne']
    linarith only [h1, hrew]
  have hkm_div_le : ((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ) ≤ (rt : ℝ) / r_lo + 1 / (b.1 : ℝ) := by
    have hk₂_gt : ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ) - 1 < (k₂ : ℝ) := by
      have hc := Nat.lt_floor_add_one (((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ))
      linarith only [hc]
    have hmul_lt : ((k.1 * M.size : ℕ) : ℝ) * r_lo < ((b.1 : ℝ) + 1) * (rt : ℝ) := by
      have hb_eq : (b.1 : ℝ) = ((k.1 * M.size : ℕ) : ℝ) + (k₂ : ℝ) := by dsimp [b]; push_cast; rfl
      have h1 : ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) - (rt : ℝ) < (k₂ : ℝ) * (rt : ℝ) := by
        have hlt := mul_lt_mul_of_pos_right hk₂_gt hrt_pos
        rw [sub_mul, div_mul_cancel₀ _ hrt_pos.ne'] at hlt
        linarith only [hlt]
      rw [mul_sub] at h1
      rw [hb_eq, add_mul, add_mul, one_mul]
      linarith only [h1]
    have h1 : ((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ) ≤ ((b.1 : ℝ) + 1) / (b.1 : ℝ) *
        ((rt : ℝ) / r_lo) := by
      rw [div_le_iff₀ hb_posR]
      calc
        ((k.1 * M.size : ℕ) : ℝ) = (((k.1 * M.size : ℕ) : ℝ) * r_lo) / r_lo := by
          field_simp [hr_lo_pos.ne']
        _ ≤ (((b.1 : ℝ) + 1) * (rt : ℝ)) / r_lo :=
          div_le_div_of_nonneg_right hmul_lt.le hr_lo_pos.le
        _ = ((b.1 : ℝ) + 1) / (b.1 : ℝ) * ((rt : ℝ) / r_lo) * (b.1 : ℝ) := by
          field_simp [hb_posR.ne', hr_lo_pos.ne']
    have h2 : ((b.1 : ℝ) + 1) / (b.1 : ℝ) * ((rt : ℝ) / r_lo) =
        (rt : ℝ) / r_lo + (1 / (b.1 : ℝ)) * ((rt : ℝ) / r_lo) := by
      field [hb_posR.ne']
    have hrt_le1 : (rt : ℝ) / r_lo ≤ 1 := (div_le_one hr_lo_pos).mpr (by linarith only [hr_lo_gt])
    have h3 : (1 / (b.1 : ℝ)) * ((rt : ℝ) / r_lo) ≤ 1 / (b.1 : ℝ) :=
      mul_le_of_le_one_right (by positivity) hrt_le1
    linarith only [h1, h2, h3]
  have hsqrt_b : C_log / Real.sqrt (b.1 : ℝ) ≤ δ_err / 2 := by
    have hb_ge_m1 : (m₁.1 : ℝ) ≤ (b.1 : ℝ) := by
      have hm1_le : m₁.1 ≤ b.1 := by
        dsimp [b, k]
        exact le_trans (Nat.le_mul_of_pos_right m₁.1 (Nat.mul_pos k₁.2 M.hSize))
          (by rw [← mul_assoc]; exact Nat.le_add_right _ _)
      exact_mod_cast hm1_le
    have hm1_ge : (C_log / (δ_err / 2)) ^ 2 ≤ (m₁.1 : ℝ) := by
      dsimp [m₁, m₁_nat]; push_cast; linarith [Nat.le_ceil ((C_log / (δ_err / 2)) ^ 2)]
    have hsqrt_ge : C_log / (δ_err / 2) ≤ Real.sqrt (b.1 : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hClog_pos.le (div_pos hδ (by norm_num : (0 : ℝ) < 2)).le)]
      exact Real.sqrt_le_sqrt (le_trans hm1_ge hb_ge_m1)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hb_posR)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (div_pos hδ (by norm_num : (0 : ℝ) < 2)).le
    have heq : (δ_err / 2) * (C_log / (δ_err / 2)) = C_log := by field_simp [hδ.ne']
    linarith only [hmul, heq]
  have hb_ge1 : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt b.2
  have htail_err : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
      C_dim * Real.log (k.1 + 1 : ℝ)) / ((b.1 : ℝ) * Real.log 2) +
      (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤ δ_err / 2 := by
    have harg1 : 1 ≤ (b.1 : ℝ) * Real.log (L.X : ℝ) + 2 := by
      have hLX : (1 : ℝ) ≤ (L.X : ℝ) := by exact_mod_cast L.hX
      linarith [mul_nonneg hb_posR.le (Real.log_nonneg hLX)]
    have harg2 : 1 ≤ (k.1 + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ k.1 from Nat.cast_nonneg _]
    have hlog1 := real_log_le_two_sqrt harg1
    have hlog2 := real_log_le_two_sqrt harg2
    have hsq1 : Real.sqrt ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) ≤
        Real.sqrt (b.1 : ℝ) * Real.sqrt (Real.log (L.X : ℝ) + 2) := by
      have hle : (b.1 : ℝ) * Real.log (L.X : ℝ) + 2 ≤
          (b.1 : ℝ) * (Real.log (L.X : ℝ) + 2) := by nlinarith only [hb_ge1]
      calc
        _ ≤ Real.sqrt ((b.1 : ℝ) * (Real.log (L.X : ℝ) + 2)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (b.1 : ℝ) * Real.sqrt (Real.log (L.X : ℝ) + 2) :=
          Real.sqrt_mul hb_posR.le _
    have hsq2 : Real.sqrt (k.1 + 1 : ℝ) ≤ Real.sqrt (b.1 : ℝ) * 2 := by
      have hk_le_b : (k.1 + 1 : ℝ) ≤ 4 * (b.1 : ℝ) := by
        have hk_le : k.1 ≤ b.1 := by dsimp [b]; nlinarith only [M.hSize]
        have hk_leR : (k.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hk_le
        linarith only [hk_leR, hb_ge1]
      calc
        _ ≤ Real.sqrt (4 * (b.1 : ℝ)) := Real.sqrt_le_sqrt hk_le_b
        _ = Real.sqrt (2 ^ 2 * (b.1 : ℝ)) := by norm_num
        _ = 2 * Real.sqrt (b.1 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (b.1 : ℝ) * 2 := by ring
    have hb_eq_sq : (b.1 : ℝ) = Real.sqrt (b.1 : ℝ) * Real.sqrt (b.1 : ℝ) :=
      (Real.mul_self_sqrt hb_posR.le).symm
    have hsqrt_pos : 0 < Real.sqrt (b.1 : ℝ) := Real.sqrt_pos.mpr hb_posR
    have hsqrt_ge1 : 1 ≤ Real.sqrt (b.1 : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb_ge1
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1
        (fun _ _ => (hsig.1 ℓ).2 _)))
      (klDiv_nonneg htBuf₀_prob hbuf.1 (fun _ _ => hbuf.2.1 _))
    have hr_nn : 0 ≤ r_type + kl_sig + kl_buf := by
      dsimp [r_lo] at hr_lo_pos; linarith only [hr_lo_pos, heps_aM_nn, hkl_nn]
    have hterm1_le : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
        C_dim * Real.log (k.1 + 1 : ℝ)) / ((b.1 : ℝ) * Real.log 2) ≤
        (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2) /
          Real.sqrt (b.1 : ℝ) := by
      have hC_nn : 0 ≤ C_dim := by positivity
      have hnum : Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
          C_dim * Real.log (k.1 + 1 : ℝ) ≤
          2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) * Real.sqrt (b.1 : ℝ) := by
        calc
          _ ≤ 2 * (Real.sqrt (b.1 : ℝ) * Real.sqrt (Real.log (L.X : ℝ) + 2)) +
              C_dim * (2 * (Real.sqrt (b.1 : ℝ) * 2)) := by
                have hc1 := mul_le_mul_of_nonneg_left hsq1 (by norm_num : (0 : ℝ) ≤ 2)
                have hc2 := mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0 : ℝ) ≤ 2)
                have hc3 := mul_le_mul_of_nonneg_left (le_trans hlog2 hc2) hC_nn
                linarith only [hlog1, hc1, hc3]
          _ = 2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim) * Real.sqrt (b.1 : ℝ) := by ring
          _ ≤ _ := by
                rw [show 2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) *
                    Real.sqrt (b.1 : ℝ) =
                  2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim) * Real.sqrt (b.1 : ℝ) +
                    4 * Real.sqrt (b.1 : ℝ) from by ring]
                linarith only [hsqrt_pos]
      calc
        (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
            ((b.1 : ℝ) * Real.log 2)
            ≤ (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) * Real.sqrt (b.1 : ℝ)) /
                (Real.sqrt (b.1 : ℝ) * Real.sqrt (b.1 : ℝ) * Real.log 2) := by
              rw [← hb_eq_sq]
              exact div_le_div_of_nonneg_right hnum (mul_pos hb_posR log_two_pos).le
        _ = (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2) /
              Real.sqrt (b.1 : ℝ) := by
            field_simp [hsqrt_pos.ne', log_two_pos.ne']
    have hterm2_le : (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤
        (r_type + kl_sig + kl_buf + 2) / Real.sqrt (b.1 : ℝ) := by
      have hsqrt_le_b : Real.sqrt (b.1 : ℝ) ≤ (b.1 : ℝ) := by
        calc
          Real.sqrt (b.1 : ℝ) = 1 * Real.sqrt (b.1 : ℝ) := (one_mul _).symm
          _ ≤ Real.sqrt (b.1 : ℝ) * Real.sqrt (b.1 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_ge1 hsqrt_pos.le
          _ = (b.1 : ℝ) := hb_eq_sq.symm
      calc
        (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) = (r_type + kl_sig + kl_buf) / (b.1 : ℝ) := by
          ring
        _ ≤ (r_type + kl_sig + kl_buf + 2) / (b.1 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only) hb_posR.le
        _ ≤ (r_type + kl_sig + kl_buf + 2) / Real.sqrt (b.1 : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hr_nn]) hsqrt_pos hsqrt_le_b
    have hdiv_eq : ((2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2 +
        (r_type + kl_sig + kl_buf + 2)) / Real.sqrt (b.1 : ℝ)) =
        (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2) /
          Real.sqrt (b.1 : ℝ) +
        (r_type + kl_sig + kl_buf + 2) / Real.sqrt (b.1 : ℝ) := by ring
    have hsum_le : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
        C_dim * Real.log (k.1 + 1 : ℝ)) / ((b.1 : ℝ) * Real.log 2) +
        (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤ C_log / Real.sqrt (b.1 : ℝ) := by
      dsimp [C_log]
      linarith only [hterm1_le, hterm2_le, hdiv_eq]
    exact le_trans hsum_le hsqrt_b
  have hfin : R_J L D hD0.le ≤ (rt : ℝ) + δ_err := by
    have h1 := div_le_div_of_nonneg_right hlogK_le hb_posR.le
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1
        (fun _ _ => (hsig.1 ℓ).2 _)))
      (klDiv_nonneg htBuf₀_prob hbuf.1 (fun _ _ => hbuf.2.1 _))
    have hr_nn : 0 ≤ r_type + kl_sig + kl_buf := by
      dsimp [r_lo] at hr_lo_pos; linarith only [hr_lo_pos, heps_aM_nn, hkl_nn]
    have hmul_le : (((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤
        ((rt : ℝ) / r_lo) * (r_type + kl_sig + kl_buf) +
          (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) := by
      calc
        _ ≤ ((rt : ℝ) / r_lo + 1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) :=
          mul_le_mul_of_nonneg_right hkm_div_le hr_nn
        _ = _ := by ring
    have hrew1 : (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) +
        (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
          Real.log 2) / (b.1 : ℝ) =
        (((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) +
          (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
            ((b.1 : ℝ) * Real.log 2) := by
      ring
    linarith only [hRJ_le_b, h1, hrew1, hmul_le, hmain_rate_le, htail_err]
  exact hfin

/-- Exact §3.5 + §6.6 + §7.5 Completeness: if `testValue T = 1`, then
    `R_J (permTestToLossTable T D r0 rt) D ≤ (rt : ℝ)`. -/
theorem permTest_completeness_core (T : PermTest) (hval : testValue T = 1)
    {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0)
    (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    R_J (permTestToLossTable T D r0 rt) D hD0.le ≤ (rt : ℝ) := by
  exact permTest_completeness_core_aux T hval hD0 hD1 hr0 hrt1 hrt2
    (compilerParamsOf T D r0 rt) (permTestToLossTable T D r0 rt)
    (compilerParamsOf_exact (T := T) hD0 hD1 hr0 hrt1 hrt2)
    (fun M k k₂ cSig hcSig cBuf hcBuf hb =>
      permTest_type_set_feasible_and_card T hD0 hD1 hr0 hrt1 hrt2 M k k₂
        cSig hcSig cBuf hcBuf hb)
    (fun b B hB dec hfeas =>
      hasJCoverSize_of_feasible_shift_orbit T hD0.le b B hB dec hfeas)

end PermTestCompleteness

end UMT2
