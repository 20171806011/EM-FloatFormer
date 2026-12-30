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
public import UMT2.Ch04_P3B_Completeness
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
# UMT-2 Chapter 4 Part 3C: PermTest Soundness Modules 6A & 6B
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section Soundness6AB

/-! ### Soundness Module 6A: Entropy Splitting, Buffer Active/Passive Branches & Eq. (6.1) -/

private lemma entropy_split_subset_le {α : Type*} [Fintype α] [Nonempty α]
    {p : α → ℝ} (hp : IsProbDist p) (S : Finset α) :
    shannonEntropy p ≤
      1 + (∑ x ∈ S, p x) * log2 (S.card : ℝ) +
        (1 - ∑ x ∈ S, p x) * log2 (Fintype.card α : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nn : 0 ≤ ∑ x ∈ S, p x := Finset.sum_nonneg (fun x _ => hp.1 x)
  have hw_le1 : ∑ x ∈ S, p x ≤ 1 := by
    calc
      ∑ x ∈ S, p x ≤ ∑ x : α, p x := Finset.sum_le_univ_sum_of_nonneg hp.1
      _ = 1 := hp.2
  have hcomp_sum : ∑ x ∈ Sᶜ, p x = 1 - ∑ x ∈ S, p x := by
    have hs := Finset.sum_add_sum_compl S p
    rw [hp.2] at hs
    linarith
  by_cases hS : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, sub_zero,
      one_mul]
    linarith [shannonEntropy_le_log2_card hp]
  · by_cases hSc : Sᶜ.card = 0
    · have hSce : Sᶜ = ∅ := Finset.card_eq_zero.mp hSc
      have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun x => by
        by_contra hx
        have hxc : x ∈ (∅ : Finset α) := hSce ▸ Finset.mem_compl.mpr hx
        simp at hxc)
      subst hSu
      simp only [hp.2, one_mul, Finset.card_univ, sub_self, zero_mul, add_zero]
      linarith [shannonEntropy_le_log2_card hp]
    · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
      have hSc_pos : (0 : ℝ) < (Sᶜ.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSc)
      let u : α → ℝ := fun x =>
        if x ∈ S then (1 / 2 : ℝ) / (S.card : ℝ) else (1 / 2 : ℝ) / (Sᶜ.card : ℝ)
      have hu : IsProbDist u := by
        refine ⟨fun x => by dsimp [u]; split_ifs <;> positivity, ?_⟩
        rw [← Finset.sum_add_sum_compl S u]
        have h1 : ∑ x ∈ S, u x = 1 / 2 := by
          have hc : ∀ x ∈ S, u x = (1 / 2 : ℝ) / (S.card : ℝ) := fun x hx => by simp [u, hx]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          field_simp [hS_pos.ne']
        have h2 : ∑ x ∈ Sᶜ, u x = 1 / 2 := by
          have hc : ∀ x ∈ Sᶜ, u x = (1 / 2 : ℝ) / (Sᶜ.card : ℝ) := fun x hx => by
            have hnotin : x ∉ S := (Finset.mem_compl.mp hx)
            simp [u, hnotin]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          field_simp [hSc_pos.ne']
        linarith
      have hu_pos : ∀ x : α, 0 < u x := fun x => by dsimp [u]; split_ifs <;> positivity
      have hkl := klDiv_nonneg hp hu (fun x _ => hu_pos x)
      unfold klDiv at hkl
      unfold shannonEntropy
      have hlog_uS : ∀ x ∈ S, log2 (u x) = -1 - log2 (S.card : ℝ) := fun x hx => by
        dsimp [u]; simp only [hx, ↓reduceIte]
        unfold log2
        rw [Real.log_div (by norm_num) hS_pos.ne', one_div, Real.log_inv]
        rw [sub_div, neg_div, div_self log_two_pos.ne']
      have hlog_uSc : ∀ x ∈ Sᶜ, log2 (u x) = -1 - log2 (Sᶜ.card : ℝ) := fun x hx => by
        have hnotin : x ∉ S := Finset.mem_compl.mp hx
        dsimp [u]; simp only [hnotin, ↓reduceIte]
        unfold log2
        have hrew : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [Real.log_div (by norm_num) hSc_pos.ne', hrew]
        field [log_two_pos.ne']
      have hpt : ∀ x : α, (if p x = 0 then (0 : ℝ) else p x * log2 (p x / u x)) =
          (if p x = 0 then 0 else p x * log2 (p x)) - p x * log2 (u x) := by
        intro x
        by_cases hx : p x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          have hpx_pos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hx)
          unfold log2
          rw [Real.log_div hpx_pos.ne' (hu_pos x).ne', sub_div]
          ring
      have hsum_u : ∑ x : α, p x * log2 (u x) =
          -(1 : ℝ) - (∑ x ∈ S, p x) * log2 (S.card : ℝ) -
            (1 - ∑ x ∈ S, p x) * log2 (Sᶜ.card : ℝ) := by
        rw [← Finset.sum_add_sum_compl S (fun x => p x * log2 (u x))]
        have h1 : ∑ x ∈ S, p x * log2 (u x) =
            (∑ x ∈ S, p x) * (-1 - log2 (S.card : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x hx => by rw [hlog_uS x hx])
        have h2 : ∑ x ∈ Sᶜ, p x * log2 (u x) =
            (1 - ∑ x ∈ S, p x) * (-1 - log2 (Sᶜ.card : ℝ)) := by
          rw [← hcomp_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x hx => by rw [hlog_uSc x hx])
        rw [h1, h2]; ring
      have hkl_rew : ∑ x : α, (if p x = 0 then (0 : ℝ) else p x * log2 (p x / u x)) =
          (∑ x : α, if p x = 0 then 0 else p x * log2 (p x)) - ∑ x : α, p x * log2 (u x) := by
        simp_rw [hpt, Finset.sum_sub_distrib]
      have hSc_le : log2 (Sᶜ.card : ℝ) ≤ log2 (Fintype.card α : ℝ) := by
        refine log2_le_log2 hSc_pos ?_
        exact_mod_cast (Finset.card_le_univ Sᶜ).trans_eq (Finset.card_univ)
      have h1mw_nn : 0 ≤ 1 - ∑ x ∈ S, p x := sub_nonneg.mpr hw_le1
      have hmul_le : (1 - ∑ x ∈ S, p x) * log2 (Sᶜ.card : ℝ) ≤
          (1 - ∑ x ∈ S, p x) * log2 (Fintype.card α : ℝ) :=
        mul_le_mul_of_nonneg_left hSc_le h1mw_nn
      linarith

/-- Buffer Bayes loss `b_p = min_a E_p bufCostQ(y, a)`. -/
noncomputable def bufBayesLoss (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  Finset.univ.inf' (fin_univ_nonempty P.N_buf_bounds.1) (fun a : Fin P.N_buf =>
    ∑ y : Fin P.N_buf, p y * (bufCostQ P y a : ℝ))

/-- Main-question supremum `g_main(p_main)` in unscaled units. -/
noncomputable def mainG (T : PermTest) (P : CompilerParams) (p_main : Fin P.M0 → ℝ) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty (by
    have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    have hM0_pos : 0 < P.M0 := by
      unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
    positivity : 0 < P.M0 * P.M0 + P.M0 ^ P.q))
    (fun qIdx => mainBayesLoss T P qIdx p_main)

lemma mainG_bounds (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    {p_main : Fin P.M0 → ℝ} (hp : IsProbDist p_main) :
    0 ≤ mainG T P p_main ∧ mainG T P p_main ≤ 2 * (P.B : ℝ) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  unfold mainG
  constructor
  · let q0 : Fin (P.M0 * P.M0 + P.M0 ^ P.q) := ⟨0, by positivity⟩
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ q0))
    refine Finset.le_inf' (fin_univ_nonempty hq_pos) _
      (fun aMain _ => Finset.sum_nonneg (fun m _ => ?_))
    exact mul_nonneg (hp.1 m) (by
      exact_mod_cast ((mainQuestionCostQ_bounds_and_zero T P hm hn hr m.1 q0.1).1 aMain).1)
  · refine Finset.sup'_le (fin_univ_nonempty (by positivity : 0 < P.M0 * P.M0 + P.M0 ^ P.q))
      _ (fun qIdx _ => ?_)
    have hact_le : ∀ m : Fin P.M0, ∃ aM : Fin P.q,
        (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ) ≤ 2 * (P.B : ℝ) := fun m => by
      obtain ⟨aM, haM⟩ := (mainQuestionCostQ_bounds_and_zero T P hm hn hr m.1 qIdx.1).2
      exact ⟨aM, by rw [haM]; norm_num⟩
    by_cases hq_lt : qIdx.1 < P.M0 * P.M0
    · let m1 : Fin P.M0 := ⟨qIdx.1 / P.M0, Nat.div_lt_of_lt_mul hq_lt⟩
      let m2 : Fin P.M0 := ⟨qIdx.1 % P.M0, Nat.mod_lt _ hM0_pos⟩
      by_cases hcond : m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r
      · let H : ℝ := (pairHeightQ P m1.1 m2.1 : ℝ)
        have hH_le : H ≤ 2 * (P.B : ℝ) := by
          have hb := (pairHeightQ_bounds P m1.1 m2.1).2
          dsimp only [H]; exact_mod_cast hb.le
        have hH_nn : 0 ≤ H := by
          dsimp only [H]; exact_mod_cast (pairHeightQ_bounds P m1.1 m2.1).1
        have hm_ne : m1 ≠ m2 := fun h => hcond.1 (congrArg Fin.val h)
        have hsum_le1 : p_main m1 + p_main m2 ≤ 1 := by
          calc
            p_main m1 + p_main m2 = ∑ m ∈ ({m1, m2} : Finset (Fin P.M0)), p_main m := by
              rw [Finset.sum_pair hm_ne]
            _ ≤ ∑ m : Fin P.M0, p_main m := Finset.sum_le_univ_sum_of_nonneg hp.1
            _ = 1 := hp.2
        by_cases hp12 : p_main m1 ≤ p_main m2
        · refine le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) ?_
          have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 0 : ℝ) =
              if m = m1 then 2 * H * p_main m1 else 0 := by
            intro m; unfold mainQuestionCostQ
            dsimp only [m1, m2] at hcond
            simp only [hq_lt, ↓reduceIte]
            rw [eq_true hcond]
            simp only [↓reduceIte]
            by_cases hm : m = m1
            · subst hm; dsimp only [m1, m2, H]
              simp only [eq_self, true_and, lt_self_iff_false, false_and, or_false, ↓reduceIte]
              push_cast; ring
            · have hne : m.1 ≠ m1.1 := fun h => hm (Fin.ext h)
              dsimp only [m1] at hne
              simp [hm, hne]
          simp only [hcost, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have h2p : 2 * p_main m1 ≤ 1 := by linarith
          calc
            2 * H * p_main m1 = H * (2 * p_main m1) := by ring
            _ ≤ H * 1 := mul_le_mul_of_nonneg_left h2p hH_nn
            _ = H := mul_one _
            _ ≤ 2 * (P.B : ℝ) := hH_le
        · let a1 : Fin P.q := ⟨1, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩
          refine le_trans (Finset.inf'_le _ (Finset.mem_univ a1)) ?_
          have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 a1.1 : ℝ) =
              if m = m2 then 2 * H * p_main m2 else 0 := by
            intro m; unfold mainQuestionCostQ
            dsimp only [m1, m2] at hcond
            simp only [hq_lt, ↓reduceIte]
            rw [eq_true hcond]
            simp only [↓reduceIte]
            by_cases hm : m = m2
            · subst hm
              have ha1p : 0 < a1.1 := by dsimp [a1]; omega
              have ha10 : a1.1 ≠ 0 := ha1p.ne'
              dsimp only [m1, m2, H]
              simp only [ha10, ha1p, eq_self, false_and, true_and, false_or, ↓reduceIte]
              push_cast; ring
            · have hne : m.1 ≠ m2.1 := fun h => hm (Fin.ext h)
              have ha10 : a1.1 ≠ 0 := by dsimp [a1]; omega
              dsimp only [m2] at hne
              simp [hm, ha10, hne]
          simp only [hcost, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have h2p : 2 * p_main m2 ≤ 1 := by linarith
          calc
            2 * H * p_main m2 = H * (2 * p_main m2) := by ring
            _ ≤ H * 1 := mul_le_mul_of_nonneg_left h2p hH_nn
            _ = H := mul_one _
            _ ≤ 2 * (P.B : ℝ) := hH_le
      · refine le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) ?_
        have hzero : ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 0 : ℝ) = 0 := by
          refine Finset.sum_eq_zero (fun m _ => ?_)
          unfold mainQuestionCostQ
          dsimp only [m1, m2] at hcond
          simp [hq_lt, hcond]
        rw [hzero]; positivity
    · let xs : Fin P.q → Fin P.M0 := natToTuple hM0_pos P.q (qIdx.1 - P.M0 * P.M0)
      by_cases hval : isValidProbe P xs = true
      · have htag : ∀ r1 r2 : Fin P.q, mainTag P (xs r1).1 = mainTag P (xs r2).1 → r1 = r2 := by
          have h1 := hval; unfold isValidProbe at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
        have xs_inj : Function.Injective xs := fun r1 r2 heq =>
          htag r1 r2 (congrArg (fun m => mainTag P m.1) heq)
        obtain ⟨r_min, _, hr_min⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hq_pos)
          (fun r => p_main (xs r))
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ r_min)) ?_
        let H : ℝ := (probeHeightQ T P xs : ℝ)
        have hprobe := probeHeightQ_bounds T P hm hn hr xs
        have hH_nn : 0 ≤ H := by dsimp only [H]; exact_mod_cast hprobe.1.le
        have hH_le : H ≤ 2 * (P.B : ℝ) := by dsimp only [H]; exact_mod_cast hprobe.2.le
        have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 r_min.1 : ℝ) =
            if m = xs r_min then (P.q : ℝ) * H * p_main (xs r_min) else 0 := by
          intro m; unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          rw [eq_true (hval : isValidProbe P xs = true)]
          simp only [↓reduceIte, r_min.2, ↓reduceDIte, Fin.eta]
          by_cases hm_eq : m = xs r_min
          · subst hm_eq; simp only [↓reduceIte]; push_cast; dsimp [H]; ring
          · have hne : (xs r_min).1 ≠ m.1 := fun h => hm_eq (Fin.ext h.symm)
            simp [hm_eq, hne]
        simp only [hcost, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hqp_le1 : (P.q : ℝ) * p_main (xs r_min) ≤ 1 := by
          calc
            (P.q : ℝ) * p_main (xs r_min) = ∑ _r : Fin P.q, p_main (xs r_min) := by simp
            _ ≤ ∑ r : Fin P.q, p_main (xs r) := Finset.sum_le_sum (fun r _ => by
                rw [← hr_min]; exact Finset.inf'_le _ (Finset.mem_univ r))
            _ = ∑ m ∈ Finset.univ.image xs, p_main m :=
                (Finset.sum_image (fun r1 _ r2 _ h => xs_inj h)).symm
            _ ≤ ∑ m : Fin P.M0, p_main m := Finset.sum_le_univ_sum_of_nonneg hp.1
            _ = 1 := hp.2
        calc
          (P.q : ℝ) * H * p_main (xs r_min) = H * ((P.q : ℝ) * p_main (xs r_min)) := by ring
          _ ≤ H * 1 := mul_le_mul_of_nonneg_left hqp_le1 hH_nn
          _ = H := mul_one _
          _ ≤ 2 * (P.B : ℝ) := hH_le
      · refine le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) ?_
        have hzero : ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 0 : ℝ) = 0 := by
          refine Finset.sum_eq_zero (fun m _ => ?_)
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          rw [eq_false (hval : isValidProbe P xs = true)]
          simp only [↓reduceIte, Rat.cast_zero, mul_zero]
        rw [hzero]; positivity

private lemma bufBayesLoss_concave {P : CompilerParams} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : IsProbDist w) (ps : ι → Fin P.N_buf → ℝ) :
    ∑ i : ι, w i * bufBayesLoss P (ps i) ≤
      bufBayesLoss P (fun y => ∑ i : ι, w i * ps i y) := by
  unfold bufBayesLoss
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf'
    (fin_univ_nonempty P.N_buf_bounds.1)
    (fun a : Fin P.N_buf => ∑ y : Fin P.N_buf, (∑ i : ι, w i * ps i y) * (bufCostQ P y a : ℝ))
  rw [haStar]
  calc
    ∑ i : ι, w i * Finset.univ.inf' (fin_univ_nonempty P.N_buf_bounds.1)
        (fun a => ∑ y : Fin P.N_buf, ps i y * (bufCostQ P y a : ℝ))
        ≤ ∑ i : ι, w i * (∑ y : Fin P.N_buf, ps i y * (bufCostQ P y aStar : ℝ)) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ aStar)) (hw.1 i))
    _ = ∑ y : Fin P.N_buf, (∑ i : ι, w i * ps i y) * (bufCostQ P y aStar : ℝ) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => by ring))

/-! ### Module 6A (cont.): Buffer Active/Passive Branches & Eq. (6.1) -/

lemma log2_two_pow (n : ℕ) : log2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
  unfold log2
  push_cast
  rw [Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']

lemma log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private lemma log2_div_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx.ne' hy.ne', sub_div]

lemma shannonEntropy_equiv_invariant {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) :
    shannonEntropy (fun a => p (e a)) = shannonEntropy p := by
  unfold shannonEntropy
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma log2_Z_num_sub_Sa (P : CompilerParams) :
    0 < log2 (P.Z_num : ℝ) - (P.Sa : ℝ) ∧ log2 (P.Z_num : ℝ) - (P.Sa : ℝ) < 1 := by
  have hZ := P.Z_num_bounds
  have h1 : (2 ^ P.Sa : ℝ) < (P.Z_num : ℝ) := by exact_mod_cast hZ.1
  have h2 : (P.Z_num : ℝ) < (2 ^ (1 + P.Sa) : ℝ) := by exact_mod_cast hZ.2
  have hlt1 : log2 ((2 ^ P.Sa : ℕ) : ℝ) < log2 (P.Z_num : ℝ) := by
    refine log2_lt_log2 (by positivity) ?_
    exact_mod_cast hZ.1
  have hlt2 : log2 (P.Z_num : ℝ) < log2 ((2 ^ (1 + P.Sa) : ℕ) : ℝ) := by
    refine log2_lt_log2 (Nat.cast_pos.mpr (lt_trans (by positivity) hZ.1)) ?_
    exact_mod_cast hZ.2
  rw [log2_two_pow] at hlt1 hlt2
  push_cast at hlt2
  constructor <;> linarith

noncomputable def permTestCs (P : CompilerParams) : ℝ :=
  (P.lSig : ℝ) * (P.kPow : ℝ) - (log2 (P.Z_num : ℝ) - (P.Sa : ℝ))

noncomputable def permTestCmain (P : CompilerParams) : ℝ :=
  (P.B : ℝ) + permTestCs P

noncomputable def permTestCb (P : CompilerParams) : ℝ :=
  log2 (P.N_buf : ℝ) - log2 (gibbsBufZ P)

noncomputable def permTestLp (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  shannonEntropy p - log2 (gibbsBufZ P)

noncomputable def permTestH0 (P : CompilerParams) : ℝ := (P.s0 : ℝ) / 8

noncomputable def permTestTheta (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  if bufBayesLoss P p ≤ (P.h : ℝ) then 1 else 0

noncomputable def permTestJp (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - permTestTheta P p) * (permTestCb P - permTestLp P p)

lemma permTestCmain_bounds (P : CompilerParams) :
    (P.B : ℝ) ≤ permTestCmain P ∧
    permTestCmain P ≤ 2 * (P.B : ℝ) ∧
    permTestCmain P + permTestCb P = (P.P0 : ℝ) := by
  have hZ := P.Z_num_bounds
  have hZa := log2_Z_num_sub_Sa P
  have hq : P.kPow ≤ P.q := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hlk_le_Sa : P.lSig * P.kPow ≤ P.Sa := by
    unfold CompilerParams.Sa
    calc
      P.lSig * P.kPow = ∑ _ℓ ∈ Finset.range P.lSig, P.kPow := by simp
      _ ≤ ∑ ℓ ∈ Finset.range P.lSig, P.aSig ℓ := by
          refine Finset.sum_le_sum (fun ℓ _ => ?_)
          unfold CompilerParams.aSig CompilerParams.wSig
          have hw : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
          nlinarith
  have hSa_le_B : P.Sa ≤ P.B := by unfold CompilerParams.B; omega
  have hlk_le_SaR : (P.lSig : ℝ) * (P.kPow : ℝ) ≤ (P.Sa : ℝ) := by exact_mod_cast hlk_le_Sa
  have hSa_le_BR : (P.Sa : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast hSa_le_B
  have h1_le_lk : 1 ≤ P.lSig * P.kPow :=
    Nat.mul_pos P.lSig_pos (lt_of_lt_of_le (by norm_num) P.five_le_kPow)
  have h1_le_lkR : (1 : ℝ) ≤ (P.lSig : ℝ) * (P.kPow : ℝ) := by exact_mod_cast h1_le_lk
  have hCs_nn : 0 ≤ permTestCs P := by unfold permTestCs; linarith
  have hCs_le_B : permTestCs P ≤ (P.B : ℝ) := by unfold permTestCs; linarith
  have hbuf := permTest_gibbs_buf_prop P
  have hh_ge32 : 32 ≤ P.h := le_trans (by unfold CompilerParams.s0; omega) P.h_bounds.1
  have hH_buf_ge : 4 ≤ P.H_buf := by unfold CompilerParams.H_buf; omega
  have h2H_gt1 : 1 < 2 ^ P.H_buf :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_buf_ge)
  have hZ_pos : (0 : ℝ) < (P.Z_num : ℝ) := Nat.cast_pos.mpr (lt_trans (by positivity) hZ.1)
  have h2Hm1_pos : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt h2H_gt1)
  have hN_eq : (P.N_buf : ℝ) = (P.Z_num : ℝ) * ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    unfold CompilerParams.N_buf; push_cast; rfl
  have hlogN : log2 (P.N_buf : ℝ) =
      log2 (P.Z_num : ℝ) + log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    rw [hN_eq, log2_mul_pos hZ_pos h2Hm1_pos]
  have hCb_eq : permTestCb P = (P.h : ℝ) - 1 + (log2 (P.Z_num : ℝ) - (P.Sa : ℝ)) := by
    unfold permTestCb
    rw [hlogN, hbuf.2.2.2]
    ring
  have hP0_eq : (P.P0 : ℝ) = (P.B : ℝ) + (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 := by
    unfold CompilerParams.P0 CompilerParams.P0_nat
    have hge1 : 1 ≤ P.B + P.lSig * P.kPow + P.h := by omega
    rw [Nat.cast_sub hge1]
    push_cast; ring
  refine ⟨by unfold permTestCmain; linarith, by unfold permTestCmain; linarith, ?_⟩
  unfold permTestCmain permTestCs
  rw [hCb_eq, hP0_eq]
  ring

private lemma permTestCb_bounds (P : CompilerParams) :
    (P.h : ℝ) - 1 < permTestCb P ∧ permTestCb P < (P.h : ℝ) := by
  have hZa := log2_Z_num_sub_Sa P
  have hbuf := permTest_gibbs_buf_prop P
  have hZ := P.Z_num_bounds
  have hh_ge32 : 32 ≤ P.h := le_trans (by unfold CompilerParams.s0; omega) P.h_bounds.1
  have hH_buf_ge : 4 ≤ P.H_buf := by unfold CompilerParams.H_buf; omega
  have h2H_gt1 : 1 < 2 ^ P.H_buf :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_buf_ge)
  have hZ_pos : (0 : ℝ) < (P.Z_num : ℝ) := Nat.cast_pos.mpr (lt_trans (by positivity) hZ.1)
  have h2Hm1_pos : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt h2H_gt1)
  have hN_eq : (P.N_buf : ℝ) = (P.Z_num : ℝ) * ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    unfold CompilerParams.N_buf; push_cast; rfl
  have hCb_eq : permTestCb P = (P.h : ℝ) - 1 + (log2 (P.Z_num : ℝ) - (P.Sa : ℝ)) := by
    unfold permTestCb
    rw [hN_eq, log2_mul_pos hZ_pos h2Hm1_pos, hbuf.2.2.2]
    ring
  rw [hCb_eq]
  constructor <;> linarith

private lemma permTest_s0_ge_pow19_B (P : CompilerParams) : 2 ^ 14 * 32 * P.B ≤ P.s0 := by
  have h1 : 2 ^ 14 * 32 * P.B ≤ 2 ^ 14 * P.q * P.B :=
    Nat.mul_le_mul_right P.B (Nat.mul_le_mul_left (2 ^ 14) P.q_ge_32)
  have h2 : 2 ^ 14 * P.q * P.B ≤ P.s0 := by
    unfold CompilerParams.s0
    exact le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  exact le_trans h1 h2

private lemma permTest_buf_slack_ge (P : CompilerParams) :
    permTestH0 P + 2 * (P.B : ℝ) ≤
      (3 / 4 : ℝ) * (((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1) := by
  have hs0_big : 2 ^ 14 * 32 * P.B ≤ P.s0 := permTest_s0_ge_pow19_B P
  have hs0_le_h : (P.s0 : ℝ) ≤ (P.h : ℝ) := by exact_mod_cast P.h_bounds.1
  have hH_le_2h : (P.H_buf : ℝ) ≤ 2 * (P.h : ℝ) := by
    unfold CompilerParams.H_buf; push_cast; linarith
  have hs0_geR : (2 ^ 19 : ℝ) * (P.B : ℝ) ≤ (P.s0 : ℝ) := by exact_mod_cast hs0_big
  have hh_big : (2 ^ 19 : ℝ) * (P.B : ℝ) ≤ (P.h : ℝ) := le_trans hs0_geR hs0_le_h
  have hB_geR : (100 : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast P.B_pos
  have hH_buf_pos : (0 : ℝ) < (P.H_buf : ℝ) := by
    have hs0_pos : 0 < P.s0 :=
      lt_of_lt_of_le (by norm_num) (le_trans (Nat.mul_le_mul_left _ P.B_pos) hs0_big)
    unfold CompilerParams.H_buf
    exact_mod_cast Nat.add_pos_right P.h hs0_pos
  set s0R : ℝ := (P.s0 : ℝ)
  set BR : ℝ := (P.B : ℝ)
  set hR : ℝ := (P.h : ℝ)
  set H_bufR : ℝ := (P.H_buf : ℝ)
  have hdiv_ge : (9 / 20 : ℝ) * s0R ≤ (s0R / H_bufR) * (hR - 2) := by
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ hH_buf_pos]
    have h1 : (9 / 20 : ℝ) * s0R * H_bufR ≤ (9 / 20 : ℝ) * s0R * (2 * hR) :=
      mul_le_mul_of_nonneg_left hH_le_2h (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have h2 : (9 / 10 : ℝ) * hR ≤ hR - 2 := by linarith
    have h3 : s0R * ((9 / 10 : ℝ) * hR) ≤ s0R * (hR - 2) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    linarith
  unfold permTestH0
  change s0R / 8 + 2 * BR ≤ (3 / 4 : ℝ) * ((s0R / H_bufR) * (hR - 2) - 1)
  linarith

private lemma permTest_buf_branches (P : CompilerParams)
    {p : Fin P.N_buf → ℝ} (hp : IsProbDist p)
    {g_val : ℝ} (hg0 : 0 ≤ g_val) (hg1 : g_val ≤ 2 * (P.B : ℝ)) :
    permTestLp P p ≤ bufBayesLoss P p ∧
    permTestLp P p ≤ permTestCb P ∧
    permTestCmain P + permTestCb P = (P.P0 : ℝ) ∧
    permTestLp P p + permTestCmain P +
      permTestTheta P p * (g_val - permTestCmain P) +
      (1 - permTestTheta P p) * permTestH0 P + permTestJp P p ≤
        g_val + bufBayesLoss P p ∧
    permTestLp P p + permTestCmain P +
      permTestTheta P p * (g_val - permTestCmain P) +
      permTestTheta P p * permTestH0 P + permTestJp P p ≤ (P.P0 : ℝ) := by
  have hN := P.N_buf_bounds
  have hN_pos : 0 < P.N_buf := hN.1
  have : Nonempty (Fin P.N_buf) := ⟨⟨0, hN_pos⟩⟩
  have hN0_lt : P.N0 < P.N_buf := hN.2.1
  have hN0_pos : 0 < P.N0 := by
    have hZ_lt := hN.2.2
    unfold CompilerParams.N0; omega
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf'
    (fin_univ_nonempty hN_pos)
    (fun a : Fin P.N_buf => ∑ y : Fin P.N_buf, p y * (bufCostQ P y a : ℝ))
  have hb_eq : bufBayesLoss P p = ∑ y : Fin P.N_buf, p y * (bufCostQ P y aStar : ℝ) := haStar
  let shiftE : Fin P.N_buf ≃ Fin P.N_buf :=
    { toFun := fun y => ⟨(y.1 + P.N_buf - aStar.1) % P.N_buf, Nat.mod_lt _ hN_pos⟩
      invFun := fun z => ⟨(z.1 + aStar.1) % P.N_buf, Nat.mod_lt _ hN_pos⟩
      left_inv := fun y => by
        ext
        have ha_lt := aStar.2
        have h1 : (y.1 + P.N_buf - aStar.1) % P.N_buf + aStar.1 ≡
            (y.1 + P.N_buf - aStar.1) + aStar.1 [MOD P.N_buf] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        have h2 : y.1 + P.N_buf - aStar.1 + aStar.1 = y.1 + P.N_buf := by omega
        rw [h2] at h1
        simpa [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt y.2] using h1
      right_inv := fun z => by
        ext
        have ha_lt := aStar.2
        have h1 : (z.1 + aStar.1) % P.N_buf + P.N_buf - aStar.1 ≡
            z.1 + aStar.1 + P.N_buf - aStar.1 [MOD P.N_buf] := by
          have hz1 := (z.1 + aStar.1) % P.N_buf
          have ha_le1 : aStar.1 ≤ (z.1 + aStar.1) % P.N_buf + P.N_buf := by omega
          have ha_le2 : aStar.1 ≤ z.1 + aStar.1 + P.N_buf := by omega
          rw [Nat.modEq_iff_dvd]
          have hsub : ((z.1 + aStar.1 + P.N_buf - aStar.1 : ℕ) : ℤ) -
              (((z.1 + aStar.1) % P.N_buf + P.N_buf - aStar.1 : ℕ) : ℤ) =
              ((z.1 + aStar.1 : ℕ) : ℤ) - (((z.1 + aStar.1) % P.N_buf : ℕ) : ℤ) := by
            omega
          rw [hsub]
          exact Nat.modEq_iff_dvd.mp (Nat.mod_modEq _ _)
        have h2 : z.1 + aStar.1 + P.N_buf - aStar.1 = z.1 + P.N_buf := by omega
        rw [h2] at h1
        simpa [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt z.2] using h1 }
  let p_sh : Fin P.N_buf → ℝ := fun z => p (shiftE.symm z)
  have hp_sh : IsProbDist p_sh := by
    refine ⟨fun z => hp.1 _, ?_⟩
    exact (Fintype.sum_equiv shiftE.symm _ _ (fun _ => rfl)).trans hp.2
  have hH_sh : shannonEntropy p_sh = shannonEntropy p :=
    shannonEntropy_equiv_invariant shiftE.symm p
  have hcost_sh : ∀ y : Fin P.N_buf, bufCostQ P y aStar =
      bufCostQ P (shiftE y) ⟨0, hN_pos⟩ := by
    intro y
    unfold bufCostQ
    have h0 : ((shiftE y).1 + P.N_buf - 0) % P.N_buf = (shiftE y).1 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (shiftE y).2]
    rw [h0]
    rfl
  have hsum_sh : ∑ y : Fin P.N_buf, p y * (bufCostQ P y aStar : ℝ) =
      ∑ z : Fin P.N_buf, p_sh z * gibbsBufCost P z := by
    refine (Fintype.sum_equiv shiftE _ _ (fun y => ?_))
    dsimp [p_sh, gibbsBufCost]
    rw [shiftE.symm_apply_apply, hcost_sh y]
  have hZ_sh : ∑ z : Fin P.N_buf, (2 : ℝ) ^ (-gibbsBufCost P z) = gibbsBufZ P := rfl
  have hkl := klDiv_gibbs_eq (gibbsBufCost P) hp_sh
  have hZ_pos_buf : 0 < gibbsBufZ P := by
    unfold gibbsBufZ
    exact Finset.sum_pos (fun _ _ => by positivity) (fin_univ_nonempty hN_pos)
  have hkl_nn : 0 ≤ klDiv p_sh (fun z => (2 : ℝ) ^ (-gibbsBufCost P z) /
      ∑ y : Fin P.N_buf, (2 : ℝ) ^ (-gibbsBufCost P y)) :=
    klDiv_nonneg hp_sh ⟨fun _ => by positivity, by
      rw [← finset_sum_div, hZ_sh, div_self hZ_pos_buf.ne']⟩ (fun _ _ => by positivity)
  have hLp_le_bp : permTestLp P p ≤ bufBayesLoss P p := by
    unfold permTestLp
    rw [hb_eq, hsum_sh, ← hH_sh, ← hZ_sh]
    linarith
  have hLp_le_Cb : permTestLp P p ≤ permTestCb P := by
    unfold permTestLp permTestCb
    have hle := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hN_pos⟩⟩ _ hp
    rw [Fintype.card_fin] at hle
    linarith
  have hCm := permTestCmain_bounds P
  have hCb := permTestCb_bounds P
  -- Subset splitting on zero-cost set `S_opt` for `aStar`
  let S_opt : Finset (Fin P.N_buf) :=
    Finset.univ.filter (fun y : Fin P.N_buf => (shiftE y).1 < P.N0)
  have hS_card : S_opt.card = P.N0 := by
    symm
    rw [← Fintype.card_fin P.N0]
    refine Finset.card_nbij'
      (fun a : Fin P.N0 => shiftE.symm ⟨a.1, lt_trans a.2 hN0_lt⟩)
      (fun y : Fin P.N_buf => if hy : (shiftE y).1 < P.N0 then ⟨(shiftE y).1, hy⟩
        else ⟨0, hN0_pos⟩) ?_ ?_ ?_ ?_
    · intro a _
      simp [S_opt, shiftE.apply_symm_apply, a.2]
    · intro _ _
      exact Finset.mem_univ _
    · intro a _
      simp [shiftE.apply_symm_apply, a.2]
    · intro y hy
      have hy' : (shiftE y).1 < P.N0 := (Finset.mem_filter.mp hy).2
      simp [hy', shiftE.symm_apply_apply]
  have hb_mass : bufBayesLoss P p = (1 - ∑ y ∈ S_opt, p y) * (P.H_buf : ℝ) := by
    rw [hb_eq]
    have hpt : ∀ y : Fin P.N_buf, p y * (bufCostQ P y aStar : ℝ) =
        if y ∈ S_opt then 0 else p y * (P.H_buf : ℝ) := by
      intro y
      have hy_mem : y ∈ S_opt ↔ (shiftE y).1 < P.N0 := by simp [S_opt]
      unfold bufCostQ
      by_cases hy : (shiftE y).1 < P.N0
      · have hmem : y ∈ S_opt := hy_mem.mpr hy
        have hlt : (y.1 + P.N_buf - aStar.1) % P.N_buf < P.N0 := hy
        simp [hmem, hlt]
      · have hnot : y ∉ S_opt := fun h => hy (hy_mem.mp h)
        have hnlt : ¬ (y.1 + P.N_buf - aStar.1) % P.N_buf < P.N0 := hy
        simp [hnot, hnlt]
    rw [Finset.sum_congr rfl (fun y _ => hpt y)]
    rw [← Finset.sum_add_sum_compl S_opt (fun y => if y ∈ S_opt then 0 else p y * (P.H_buf : ℝ))]
    have h1 : ∑ y ∈ S_opt, (if y ∈ S_opt then (0 : ℝ) else p y * (P.H_buf : ℝ)) = 0 :=
      Finset.sum_eq_zero (fun y hy => by simp [hy])
    have h2 : ∑ y ∈ S_optᶜ, (if y ∈ S_opt then (0 : ℝ) else p y * (P.H_buf : ℝ)) =
        (∑ y ∈ S_optᶜ, p y) * (P.H_buf : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y hy => by
        have hnot : y ∉ S_opt := Finset.mem_compl.mp hy
        simp [hnot])
    have hcompl : ∑ y ∈ S_optᶜ, p y = 1 - ∑ y ∈ S_opt, p y := by
      have h := Finset.sum_add_sum_compl S_opt p
      rw [hp.2] at h; linarith
    rw [h1, zero_add, h2, hcompl]
  have hs0_ge32 : 32 ≤ P.s0 := by unfold CompilerParams.s0; omega
  have hh_ge32 : 32 ≤ P.h := le_trans hs0_ge32 P.h_bounds.1
  have hH_buf_pos : (0 : ℝ) < (P.H_buf : ℝ) := by
    unfold CompilerParams.H_buf; exact_mod_cast (by omega : 0 < P.h + P.s0)
  have hsplit := entropy_split_subset_le hp S_opt
  rw [Fintype.card_fin, hS_card] at hsplit
  have hsum_S : ∑ y ∈ S_opt, p y = 1 - bufBayesLoss P p / (P.H_buf : ℝ) := by
    rw [hb_mass]; field [hH_buf_pos.ne']
  have h1mS : 1 - ∑ y ∈ S_opt, p y = bufBayesLoss P p / (P.H_buf : ℝ) := by
    rw [hsum_S]; ring
  have hN_div_N0 : (P.h : ℝ) - 2 ≤ log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ) := by
    have hZ := P.Z_num_bounds
    have hZ_lt := hN.2.2
    have hZ_pos_nat : 0 < P.Z_num := lt_trans (Nat.pow_pos (by norm_num)) hZ.1
    have hN0_lt_pow : P.N0 < 2 ^ (1 + P.Sa + P.s0) := by
      unfold CompilerParams.N0; omega
    have h2H_ge : 2 ^ (P.H_buf - 1) ≤ 2 ^ P.H_buf - 1 := by
      have hge1 : 1 ≤ P.H_buf := by unfold CompilerParams.H_buf; omega
      have hpow_ge : 2 ≤ 2 ^ (P.H_buf - 1) :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by
          unfold CompilerParams.H_buf; omega))
      have hpow_eq : 2 ^ P.H_buf = 2 * 2 ^ (P.H_buf - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hge1]
      omega
    have hN_ge_pow : 2 ^ (P.Sa + P.H_buf - 1) ≤ P.N_buf := by
      unfold CompilerParams.N_buf
      have hexp : P.Sa + P.H_buf - 1 = P.Sa + (P.H_buf - 1) := by
        unfold CompilerParams.H_buf; omega
      calc
        2 ^ (P.Sa + P.H_buf - 1) = 2 ^ P.Sa * 2 ^ (P.H_buf - 1) := by
            rw [hexp, pow_add]
        _ ≤ P.Z_num * (2 ^ P.H_buf - 1) := Nat.mul_le_mul hZ.1.le h2H_ge
    have hN0_mul : P.N0 * 2 ^ (P.h - 2) < P.N_buf := by
      have hexp2 : (1 + P.Sa + P.s0) + (P.h - 2) = P.Sa + P.H_buf - 1 := by
        unfold CompilerParams.H_buf; omega
      calc
        P.N0 * 2 ^ (P.h - 2) < 2 ^ (1 + P.Sa + P.s0) * 2 ^ (P.h - 2) :=
            Nat.mul_lt_mul_of_pos_right hN0_lt_pow (pow_pos (by norm_num) _)
        _ = 2 ^ (P.Sa + P.H_buf - 1) := by
            rw [← pow_add, hexp2]
        _ ≤ P.N_buf := hN_ge_pow
    have hpow_h_pos : 0 < 2 ^ (P.h - 2) := pow_pos (by norm_num) _
    have hpow_h_posR : (0 : ℝ) < ((2 ^ (P.h - 2) : ℕ) : ℝ) := Nat.cast_pos.mpr hpow_h_pos
    have hlt_log := log2_lt_log2 (Nat.cast_pos.mpr (Nat.mul_pos hN0_pos hpow_h_pos))
      (by exact_mod_cast hN0_mul : ((P.N0 * 2 ^ (P.h - 2) : ℕ) : ℝ) < (P.N_buf : ℝ))
    rw [Nat.cast_mul, log2_mul_pos (Nat.cast_pos.mpr hN0_pos) hpow_h_posR, log2_two_pow]
      at hlt_log
    have hh_sub : ((P.h - 2 : ℕ) : ℝ) = (P.h : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hh_sub] at hlt_log
    linarith
  have hCb_sub_Lp_eq : permTestCb P - permTestLp P p =
      log2 (P.N_buf : ℝ) - shannonEntropy p := by
    unfold permTestCb permTestLp; ring
  have h1mb_nn : 0 ≤ 1 - bufBayesLoss P p / (P.H_buf : ℝ) := by
    rw [← hsum_S]
    exact Finset.sum_nonneg (fun y _ => hp.1 y)
  have hCb_sub_Lp_ge :
      (1 - bufBayesLoss P p / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 ≤
        permTestCb P - permTestLp P p := by
    rw [hCb_sub_Lp_eq]
    have h1 : log2 (P.N_buf : ℝ) - shannonEntropy p ≥
        (∑ y ∈ S_opt, p y) * (log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ)) - 1 := by
      have heq : log2 (P.N_buf : ℝ) -
          (1 + (∑ y ∈ S_opt, p y) * log2 (P.N0 : ℝ) +
            (1 - ∑ y ∈ S_opt, p y) * log2 (P.N_buf : ℝ)) =
          (∑ y ∈ S_opt, p y) * (log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ)) - 1 := by ring
      linarith
    have h2 : (∑ y ∈ S_opt, p y) * ((P.h : ℝ) - 2) ≤
        (∑ y ∈ S_opt, p y) * (log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hN_div_N0 (Finset.sum_nonneg (fun _ _ => hp.1 _))
    rw [← hsum_S]
    linarith
  -- Key numerical slack: `(3/4) * ((s0 / (h + s0)) * (h - 2) - 1) ≥ s0 / 8 + 2 * B`
  have hslack_ge : permTestH0 P + 2 * (P.B : ℝ) ≤
      (3 / 4 : ℝ) * (((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1) :=
    permTest_buf_slack_ge P
  have hslack_full : permTestH0 P + 2 * (P.B : ℝ) ≤
      ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 := by
    have h0 : 0 ≤ permTestH0 P + 2 * (P.B : ℝ) := by unfold permTestH0; positivity
    linarith
  refine ⟨hLp_le_bp, hLp_le_Cb, hCm.2.2, ?_, ?_⟩
  · by_cases hact : bufBayesLoss P p ≤ (P.h : ℝ)
    · have hθ : permTestTheta P p = 1 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = 0 := by unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      linarith
    · have hθ : permTestTheta P p = 0 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = (1 / 4 : ℝ) * (permTestCb P - permTestLp P p) := by
        unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      have hb_gt : (P.h : ℝ) < bufBayesLoss P p := lt_of_not_ge hact
      have hbp_sub_Lp_ge_Cb :
          permTestCb P - permTestLp P p ≤ bufBayesLoss P p - permTestLp P p := by
        linarith [hCb.2]
      have hbp_sub_Lp_ge :
          (P.h : ℝ) - (P.h : ℝ) + ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 ≤
            bufBayesLoss P p - permTestLp P p := by
        have hlin : (1 - bufBayesLoss P p / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) =
            (P.h : ℝ) - 2 - bufBayesLoss P p * (((P.h : ℝ) - 2) / (P.H_buf : ℝ)) := by ring
        have hcoeff_pos : 0 ≤ 1 - (((P.h : ℝ) - 2) / (P.H_buf : ℝ)) := by
          rw [sub_nonneg, div_le_one hH_buf_pos]
          unfold CompilerParams.H_buf; push_cast; linarith
        have hstep : ((P.h : ℝ) - permTestCb P) +
            ((P.h : ℝ) - 2 - (P.h : ℝ) * (((P.h : ℝ) - 2) / (P.H_buf : ℝ))) - 1 ≤
            (bufBayesLoss P p - permTestCb P) + (permTestCb P - permTestLp P p) := by
          have hmul_b : (P.h : ℝ) * (1 - (((P.h : ℝ) - 2) / (P.H_buf : ℝ))) ≤
              bufBayesLoss P p * (1 - (((P.h : ℝ) - 2) / (P.H_buf : ℝ))) :=
            mul_le_mul_of_nonneg_right hb_gt.le hcoeff_pos
          linarith [hCb_sub_Lp_ge, hCb.2]
        have hs0_eq : 1 - (P.h : ℝ) / (P.H_buf : ℝ) = (P.s0 : ℝ) / (P.H_buf : ℝ) := by
          have hH_eq : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
            unfold CompilerParams.H_buf; push_cast; rfl
          field_simp [hH_buf_pos.ne']; linarith
        have hs0_eq2 : (P.h : ℝ) - 2 - (P.h : ℝ) * (((P.h : ℝ) - 2) / (P.H_buf : ℝ)) =
            ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) := by
          rw [← hs0_eq]; ring
        linarith [hstep, hs0_eq2]
      have h34 : permTestCmain P + permTestH0 P ≤
          (3 / 4 : ℝ) * (bufBayesLoss P p - permTestLp P p) := by
        linarith [hCm.2.1, hslack_ge, hbp_sub_Lp_ge]
      linarith [h34, hbp_sub_Lp_ge_Cb]
  · by_cases hact : bufBayesLoss P p ≤ (P.h : ℝ)
    · have hθ : permTestTheta P p = 1 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = 0 := by unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      have h1mb_ge : (P.s0 : ℝ) / (P.H_buf : ℝ) ≤ 1 - bufBayesLoss P p / (P.H_buf : ℝ) := by
        have hdiv : bufBayesLoss P p / (P.H_buf : ℝ) ≤ (P.h : ℝ) / (P.H_buf : ℝ) :=
          div_le_div_of_nonneg_right hact hH_buf_pos.le
        have hs0_eq : 1 - (P.h : ℝ) / (P.H_buf : ℝ) = (P.s0 : ℝ) / (P.H_buf : ℝ) := by
          have hH_eq : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
            unfold CompilerParams.H_buf; push_cast; rfl
          field_simp [hH_buf_pos.ne']; linarith
        linarith
      have hCb_ge : ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 ≤
          permTestCb P - permTestLp P p := by
        have hh2 : (0 : ℝ) ≤ (P.h : ℝ) - 2 := by
          have hh32 : (32 : ℝ) ≤ (P.h : ℝ) := by exact_mod_cast hh_ge32
          linarith
        have hm := mul_le_mul_of_nonneg_right h1mb_ge hh2
        linarith [hCb_sub_Lp_ge]
      linarith [hCm.2.2, hslack_full, hCb_ge]
    · have hθ : permTestTheta P p = 0 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = (1 / 4 : ℝ) * (permTestCb P - permTestLp P p) := by
        unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      have h0 : 0 ≤ permTestCb P - permTestLp P p := by linarith [hLp_le_Cb]
      linarith [hCm.2.2]

private lemma fin_val_cast {n m : ℕ} (h : n = m) (i : Fin n) : (Fin.cast h i).1 = i.1 := by
  subst h; rfl

private def finMulEquiv (M0 N_buf : ℕ) (hN : 0 < N_buf) :
    Fin M0 × Fin N_buf ≃ Fin (M0 * N_buf) where
  toFun my := ⟨my.1.1 * N_buf + my.2.1, by
    calc
      my.1.1 * N_buf + my.2.1 < my.1.1 * N_buf + N_buf := Nat.add_lt_add_left my.2.2 _
      _ = (my.1.1 + 1) * N_buf := by ring
      _ ≤ M0 * N_buf := Nat.mul_le_mul_right _ my.1.2⟩
  invFun x := (⟨x.1 / N_buf, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.2 (Nat.mul_comm M0 N_buf))⟩,
    ⟨x.1 % N_buf, Nat.mod_lt _ hN⟩)
  left_inv my := by
    ext <;> dsimp only
    · rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt my.2.2, zero_add]
    · rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt my.2.2]
  right_inv x := by ext; dsimp; rw [mul_comm, Nat.div_add_mod]

private lemma permTest_g_lower_split (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    {p : Fin (permTestToLossTable T D r0 rt).X → ℝ} (hp : IsProbDist p) :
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
    min (P.P0 : ℝ) (mainG T P p_main + bufBayesLoss P p_buf) ≤
      (P.denom : ℝ) * g (permTestToLossTable T D r0 rt) p := by
  intro P p_main p_buf
  let L := permTestToLossTable T D r0 rt
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  have heq_X : L.X = P.M0 * P.N_buf := permTestToLossTable_X T D r0 rt
  have heq_Q : L.Q = P.M0 * P.M0 + P.M0 ^ P.q := permTestToLossTable_Q T D r0 rt
  let e : Fin P.M0 × Fin P.N_buf ≃ Fin L.X :=
    (finMulEquiv P.M0 P.N_buf hN_pos).trans (finCongr heq_X.symm)
  have he_val : ∀ m y, (e (m, y)).1 = m.1 * P.N_buf + y.1 := fun m y =>
    fin_val_cast heq_X.symm _
  have hp_main_eq : ∀ m, p_main m = ∑ y : Fin P.N_buf, p (e (m, y)) := fun _ =>
    Finset.sum_congr rfl (fun _ _ => congrArg p (Fin.ext (fin_val_cast heq_X.symm _).symm))
  have hp_buf_eq : ∀ y, p_buf y = ∑ m : Fin P.M0, p (e (m, y)) := fun _ =>
    Finset.sum_congr rfl (fun _ _ => congrArg p (Fin.ext (fin_val_cast heq_X.symm _).symm))
  obtain ⟨qStar, _, hqStar⟩ := Finset.exists_mem_eq_sup'
    (fin_univ_nonempty (by positivity : 0 < P.M0 * P.M0 + P.M0 ^ P.q))
    (fun qIdx => mainBayesLoss T P qIdx p_main)
  have hmainG_eq : mainG T P p_main = mainBayesLoss T P qStar p_main := by
    unfold mainG; exact hqStar
  let qL : Fin L.Q := ⟨qStar.1, by rw [heq_Q]; exact qStar.2⟩
  have hg_ge : h_q L p qL ≤ g L p := Finset.le_sup' (fun q => h_q L p q) (Finset.mem_univ qL)
  rw [hmainG_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg_ge hden_pos.le)
  unfold h_q
  obtain ⟨act, _, hact_eq⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty L.hA)
    (fun a : Fin L.A => ∑ x : Fin L.X, p x * (L.c x qL a : ℝ))
  rw [hact_eq]
  by_cases hact : act.1 < P.q * P.N_buf
  · let aMain : Fin P.q := ⟨act.1 / P.N_buf,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hact (Nat.mul_comm P.q P.N_buf))⟩
    let aBuf : Fin P.N_buf := ⟨act.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
    have hsum_split : (P.denom : ℝ) * ∑ x : Fin L.X, p x * (L.c x qL act : ℝ) =
        (∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ)) +
          ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
      have hpt : ∀ m : Fin P.M0, (P.denom : ℝ) * ∑ y : Fin P.N_buf,
          p (e (m, y)) * (L.c (e (m, y)) qL act : ℝ) =
          p_main m * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ) +
            ∑ y : Fin P.N_buf, p (e (m, y)) * (bufCostQ P y aBuf : ℝ) := by
        intro m
        rw [Finset.mul_sum]
        have hin : ∀ y : Fin P.N_buf, (P.denom : ℝ) *
            (p (e (m, y)) * (L.c (e (m, y)) qL act : ℝ)) =
            p (e (m, y)) * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ) +
              p (e (m, y)) * (bufCostQ P y aBuf : ℝ) := by
          intro y
          have hdiv : (e (m, y)).1 / P.N_buf = m.1 := by
            rw [he_val m y, add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
              Nat.div_eq_of_lt y.2, zero_add]
          have hmod : (e (m, y)).1 % P.N_buf = y.1 := by
            rw [he_val m y, add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
          have hy_fin : (⟨(e (m, y)).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = y := by
            ext; exact hmod
          have hc_eq := permTestToLossTable_c_eq T D r0 rt (P := P) rfl
            heq_X heq_Q (permTestToLossTable_A T D r0 rt) (e (m, y)) qL act
          rw [hc_eq]
          simp only [fin_val_cast, hact, ↓reduceIte, hdiv, hy_fin]
          have hqL_val : qL.1 = qStar.1 := rfl
          have haM_val : act.1 / P.N_buf = aMain.1 := rfl
          have haB_eq : (⟨act.1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩ : Fin P.N_buf) =
              aBuf := rfl
          rw [hqL_val, haM_val, haB_eq]
          push_cast
          field [hden_pos.ne']
        rw [Finset.sum_congr rfl (fun y _ => hin y), Finset.sum_add_distrib, ← Finset.sum_mul,
          hp_main_eq m]
      rw [Finset.sum_congr rfl (fun m _ => hpt m), Finset.sum_add_distrib]
      refine congrArg (_ + ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hp_buf_eq y])
    rw [hsum_split]
    have hm_le : mainBayesLoss T P qStar p_main ≤
        ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ) := by
      unfold mainBayesLoss
      exact Finset.inf'_le _ (Finset.mem_univ aMain)
    have hb_le : bufBayesLoss P p_buf ≤ ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ) := by
      unfold bufBayesLoss
      exact Finset.inf'_le _ (Finset.mem_univ aBuf)
    exact le_trans (min_le_right _ _) (add_le_add hm_le hb_le)
  · have hpen : (P.denom : ℝ) * ∑ x : Fin L.X, p x * (L.c x qL act : ℝ) = (P.P0 : ℝ) := by
      have hc : ∀ x : Fin L.X, (L.c x qL act : ℝ) = (P.P0 : ℝ) / (P.denom : ℝ) := fun x => by
        have hc_eq := permTestToLossTable_c_eq T D r0 rt (P := P) rfl
          heq_X heq_Q (permTestToLossTable_A T D r0 rt) x qL act
        rw [hc_eq]
        simp only [fin_val_cast, hact, ↓reduceIte]
        push_cast
        rfl
      simp_rw [hc, ← Finset.sum_mul, hp.2, one_mul]
      field [hden_pos.ne']
    rw [hpen]
    exact min_le_left _ _

noncomputable def permTestMainEquivBuf (P : CompilerParams) (b : ℕ) :
    Word P.M b ≃ Word P.M0 b × Word P.N_buf b :=
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
  { toFun := fun u =>
      (fun i => ⟨(u i).1 / P.N_buf, Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; exact (u i).2)⟩,
       fun i => ⟨(u i).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩)
    invFun := fun xy i => ⟨(xy.1 i).1 * P.N_buf + (xy.2 i).1, by
      change (xy.1 i).1 * P.N_buf + (xy.2 i).1 < P.M0 * P.N_buf
      calc
        (xy.1 i).1 * P.N_buf + (xy.2 i).1 < (xy.1 i).1 * P.N_buf + P.N_buf :=
          Nat.add_lt_add_left (xy.2 i).2 _
        _ = ((xy.1 i).1 + 1) * P.N_buf := by ring
        _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ (xy.1 i).2⟩
    left_inv := fun u => by ext i; dsimp; rw [mul_comm, Nat.div_add_mod]
    right_inv := fun xy => by
      ext i
      · dsimp only
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
          Nat.div_eq_of_lt (xy.2 i).2, zero_add]
      · dsimp only
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (xy.2 i).2] }

private lemma permTestMainEquivBuf_fst_val (P : CompilerParams) (b : ℕ)
    (u : Word P.M b) (i : Fin b) :
    ((permTestMainEquivBuf P b u).1 i).1 = (u i).1 / P.N_buf := rfl

private lemma permTestMainEquivBuf_snd_val (P : CompilerParams) (b : ℕ)
    (u : Word P.M b) (i : Fin b) :
    ((permTestMainEquivBuf P b u).2 i).1 = (u i).1 % P.N_buf := rfl

private lemma permTest_eq_6_1_aux (T : PermTest) (P : CompilerParams)
    (gL : (Fin P.M → ℝ) → ℝ) {D r0 rt : ℚ} (hD0 : 0 < D)
    (hP_exact : P.D = D ∧ P.r0 = r0 ∧ P.rt = rt)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (hg_split : ∀ (q_i : Fin P.M → ℝ), IsProbDist q_i →
      let q_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
        q_i ⟨m.1 * P.N_buf + y.1, by
          change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      let q_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
        q_i ⟨m.1 * P.N_buf + y.1, by
          change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      min (P.P0 : ℝ) (mainG T P q_main + bufBayesLoss P q_buf) ≤ (P.denom : ℝ) * gL q_i)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word P.M b.1 → ℝ)
    (hμ : ∀ z, IsProbDist (μ z))
    {D_lim K_bound : ℝ}
    (h_cost : ∑ z : ι, w z *
      (∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1, if u i = x then μ z u else 0)) ≤
        (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 (P.M : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let thetaBar : ι → Fin b.1 → ℝ := fun z i =>
      ∑ x : Word P.M0 b.1, px z x * permTestTheta P (pbuf z x i)
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (∀ z, 0 ≤ gammaCorr z) ∧
    (∀ z, 0 ≤ gammaBuf z) ∧
    ∑ z : ι, w z * ((∑ i : Fin b.1,
        (thetaBar z i * (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0) -
          permTestCmain P) +
        permTestH0 P * min (thetaBar z i) (1 - thetaBar z i))) + gammaCorr z + gammaBuf z) ≤
      (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) +
        (log2 K_bound - (b.1 : ℝ) * (rt : ℝ)) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
  intro eMB px pbuf thetaBar gammaCorr gammaBuf
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  have heq_X : P.M = P.M0 * P.N_buf := rfl
  have hCm := permTestCmain_bounds P
  have hCb := permTestCb_bounds P
  have hfst_val : ∀ (u : Word P.M b.1) (i : Fin b.1),
      ((eMB u).1 i).1 = (u i).1 / P.N_buf := fun u i =>
    permTestMainEquivBuf_fst_val P b.1 u i
  have hsnd_val : ∀ (u : Word P.M b.1) (i : Fin b.1),
      ((eMB u).2 i).1 = (u i).1 % P.N_buf := fun u i =>
    permTestMainEquivBuf_snd_val P b.1 u i
  have sum_eMB_eq : ∀ (f : Word P.M b.1 → ℝ),
      (∑ u : Word P.M b.1, f u) =
        ∑ x : Word P.M0 b.1, ∑ v : Word P.N_buf b.1, f (eMB.symm (x, v)) := fun f =>
    (Fintype.sum_equiv eMB f (fun xy => f (eMB.symm xy)) (fun u => by
      have h : eMB.symm (eMB u) = u := eMB.symm_apply_apply u
      rw [h])).trans (Fintype.sum_prod_type (f := fun xy => f (eMB.symm xy)))
  have hjoint : ∀ z : ι, IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 =>
      μ z (eMB.symm xy)) := fun z => by
    refine ⟨fun xy => (hμ z).1 _, ?_⟩
    exact (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans (hμ z).2
  have hpx_prob : ∀ z : ι, IsProbDist (px z) := fun z => margLeft_isProbDist (hjoint z)
  have hpbuf_prob : ∀ z x i, px z x ≠ 0 → IsProbDist (pbuf z x i) := fun z x i hx =>
    marginal_isProbDist (condProb_isProbDist (hjoint z) hx) i
  have hgammaCorr_nn : ∀ z : ι, 0 ≤ gammaCorr z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => ?_)
    by_cases hx : px z x = 0
    · simp [hx]
    · refine mul_nonneg ((hpx_prob z).1 x) (sub_nonneg.mpr ?_)
      exact shannonEntropy_word_le_sum_marginals b.1 (condProb_isProbDist (hjoint z) hx)
  have hgammaBuf_nn : ∀ z : ι, 0 ≤ gammaBuf z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => ?_)
    by_cases hx : px z x = 0
    · simp [hx]
    · refine mul_nonneg ((hpx_prob z).1 x) (Finset.sum_nonneg (fun i _ => ?_))
      have hbr := permTest_buf_branches P (hpbuf_prob z x i hx)
        (g_val := 0) le_rfl (by positivity)
      unfold permTestJp
      have hθ01 : 0 ≤ 1 - permTestTheta P (pbuf z x i) := by
        unfold permTestTheta; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (by norm_num) hθ01) (sub_nonneg.mpr hbr.2.1)
  have hsingle_z : ∀ z : ι,
      (∑ i : Fin b.1,
        (thetaBar z i * (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0) -
          permTestCmain P) +
        permTestH0 P * min (thetaBar z i) (1 - thetaBar z i))) + gammaCorr z + gammaBuf z ≤
      shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        (b.1 : ℝ) * (P.P0 : ℝ) +
        (P.denom : ℝ) * ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1,
          if u i = x then μ z u else 0) := by
    intro z
    have hH_mu : shannonEntropy (μ z) = shannonEntropy (px z) +
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          gammaCorr z := by
      have hinv := shannonEntropy_equiv_invariant eMB.symm (μ z)
      have hch := entropy_chain_rule (hjoint z)
      change shannonEntropy (fun xy => μ z (eMB.symm xy)) = shannonEntropy (μ z) at hinv
      rw [hinv] at hch
      have heq_px : margLeft (fun xy => μ z (eMB.symm xy)) = px z := rfl
      rw [heq_px] at hch
      dsimp [gammaCorr]
      rw [hch]
      have hpt : ∀ x : Word P.M0 b.1,
          px z x * shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
            px z x * ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
              shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x)) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib]
      ring
    have h_coord : ∀ i : Fin b.1,
        thetaBar z i * (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0) -
          permTestCmain P) +
        permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) +
        ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
          permTestJp P (pbuf z x i)) ≤
        (P.denom : ℝ) * gL (fun x => ∑ u : Word P.M b.1, if u i = x then μ z u else 0) := by
      intro i
      let q_i : Fin P.M → ℝ := fun x => ∑ u : Word P.M b.1, if u i = x then μ z u else 0
      have hq_i_prob : IsProbDist q_i := marginal_isProbDist (hμ z) i
      let q_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
        q_i ⟨m.1 * P.N_buf + y.1, by
          rw [heq_X]
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      let q_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
        q_i ⟨m.1 * P.N_buf + y.1, by
          rw [heq_X]
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      have hq_main_eq : q_main = fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0 := by
        ext m
        dsimp [q_main, q_i, px, margLeft]
        have hsum_u : ∑ y : Fin P.N_buf, ∑ u : Word P.M b.1,
            (if u i = ⟨m.1 * P.N_buf + y.1, by
              rw [heq_X]
              calc
                m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                _ = (m.1 + 1) * P.N_buf := by ring
                _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
            ∑ x : Word P.M0 b.1, if x i = m then ∑ v : Word P.N_buf b.1, μ z (eMB.symm (x, v))
            else 0 := by
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word P.M b.1,
              (∑ y : Fin P.N_buf, if u i = ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
              if (eMB u).1 i = m then μ z u else 0 := by
            intro u
            by_cases hxi : (eMB u).1 i = m
            · simp only [hxi, ↓reduceIte]
              have hu_eq : u i = ⟨m.1 * P.N_buf + ((eMB u).2 i).1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + ((eMB u).2 i).1 < m.1 * P.N_buf + P.N_buf :=
                    Nat.add_lt_add_left ((eMB u).2 i).2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                ext
                dsimp only
                have hxi_v : (u i).1 / P.N_buf = m.1 := by
                  rw [← hfst_val u i, hxi]
                rw [← hxi_v, hsnd_val u i, mul_comm, Nat.div_add_mod]
              rw [Finset.sum_eq_single ((eMB u).2 i)]
              · simp [hu_eq]
              · intro y _ hy
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  rw [heq_X]
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq
                  apply hy
                  ext
                  have hval := congrArg Fin.val heq
                  dsimp only at hval
                  rw [hsnd_val u i, hval, add_comm, mul_comm,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hxi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun y _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq
                apply hxi
                ext
                have hval := congrArg Fin.val heq
                dsimp only at hval
                rw [hfst_val u i, hval, add_comm, mul_comm,
                  Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt y.2, zero_add]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u), sum_eMB_eq]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have happly : ∀ v : Word P.N_buf b.1, (eMB (eMB.symm (x, v))).1 = x := fun v =>
            congrArg Prod.fst (eMB.apply_symm_apply (x, v))
          by_cases hxi : x i = m
          · simp only [hxi, ↓reduceIte]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [happly v]; simp [hxi]
          · simp only [hxi, ↓reduceIte]
            refine Finset.sum_eq_zero (fun v _ => ?_)
            rw [happly v]; simp [hxi]
        exact hsum_u
      have hq_buf_eq : q_buf = fun y => ∑ x : Word P.M0 b.1, px z x * pbuf z x i y := by
        ext y
        dsimp [q_buf, q_i, pbuf, condProb, px, margLeft]
        have hsum_u : ∑ m : Fin P.M0, ∑ u : Word P.M b.1,
            (if u i = ⟨m.1 * P.N_buf + y.1, by
              rw [heq_X]
              calc
                m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                _ = (m.1 + 1) * P.N_buf := by ring
                _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
            ∑ x : Word P.M0 b.1, (∑ v : Word P.N_buf b.1, μ z (eMB.symm (x, v))) *
              ∑ v : Word P.N_buf b.1, (if v i = y then
                (if (∑ v' : Word P.N_buf b.1, μ z (eMB.symm (x, v'))) = 0 then 0
                  else μ z (eMB.symm (x, v)) / ∑ v' : Word P.N_buf b.1, μ z (eMB.symm (x, v')))
                else 0) := by
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word P.M b.1,
              (∑ m : Fin P.M0, if u i = ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
              if (eMB u).2 i = y then μ z u else 0 := by
            intro u
            by_cases hyi : (eMB u).2 i = y
            · simp only [hyi, ↓reduceIte]
              rw [Finset.sum_eq_single ((eMB u).1 i)]
              · have heq : u i = ⟨((eMB u).1 i).1 * P.N_buf + y.1, by
                  rw [heq_X]
                  calc
                    ((eMB u).1 i).1 * P.N_buf + y.1 < ((eMB u).1 i).1 * P.N_buf + P.N_buf :=
                      Nat.add_lt_add_left y.2 _
                    _ = (((eMB u).1 i).1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ ((eMB u).1 i).2⟩ := by
                  ext
                  dsimp only
                  have hyi_v : (u i).1 % P.N_buf = y.1 := by
                    rw [← hsnd_val u i, hyi]
                  rw [← hyi_v, hfst_val u i, mul_comm, Nat.div_add_mod]
                simp [heq]
              · intro m _ hm_ne
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  rw [heq_X]
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq; apply hm_ne; ext
                  have hval := congrArg Fin.val heq
                  dsimp only at hval
                  rw [hfst_val u i, hval, add_comm, mul_comm,
                    Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt y.2, zero_add]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hyi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun m _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq; apply hyi; ext
                have hval := congrArg Fin.val heq
                dsimp only at hval
                rw [hsnd_val u i, hval, add_comm, mul_comm,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u), sum_eMB_eq]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have happly : ∀ v : Word P.N_buf b.1, (eMB (eMB.symm (x, v))).2 = v := fun v =>
            congrArg Prod.snd (eMB.apply_symm_apply (x, v))
          simp_rw [happly]
          by_cases hx : (∑ v' : Word P.N_buf b.1, μ z (eMB.symm (x, v'))) = 0
          · have h0 : ∀ v : Word P.N_buf b.1, μ z (eMB.symm (x, v)) = 0 := fun v =>
              le_antisymm (le_of_not_gt (fun hgt => by
                have hle := Finset.single_le_sum (fun v' _ => (hμ z).1 (eMB.symm (x, v')))
                  (Finset.mem_univ v)
                linarith)) ((hμ z).1 _)
            simp only [h0, zero_div, ite_self, mul_zero, Finset.sum_const_zero]
          · simp only [hx, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            split_ifs with hv
            · exact (mul_div_cancel₀ _ hx).symm
            · simp
        exact hsum_u
      have hg_low := hg_split q_i hq_i_prob
      dsimp only at hg_low
      change min (P.P0 : ℝ) (mainG T P q_main + bufBayesLoss P q_buf) ≤ (P.denom : ℝ) * gL q_i
        at hg_low
      have hqm_prob : IsProbDist q_main := by
        rw [hq_main_eq]; exact marginal_isProbDist (hpx_prob z) i
      have hg_bnd := mainG_bounds T P hm hn hr hqm_prob
      let g_i : ℝ := mainG T P q_main
      have hcon : ∑ x : Word P.M0 b.1, px z x * bufBayesLoss P (pbuf z x i) ≤
          bufBayesLoss P q_buf := by
        rw [hq_buf_eq]
        exact bufBayesLoss_concave (px z) (hpx_prob z) (fun x => pbuf z x i)
      have hbr1 : ∑ x : Word P.M0 b.1, px z x *
          (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
          g_i + bufBayesLoss P q_buf := by
        have hsum_le : ∑ x : Word P.M0 b.1, px z x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
            ∑ x : Word P.M0 b.1, px z x * (g_i + bufBayesLoss P (pbuf z x i)) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          by_cases hx : px z x = 0
          · simp [hx]
          · exact mul_le_mul_of_nonneg_left
              (permTest_buf_branches P (hpbuf_prob z x i hx) hg_bnd.1 hg_bnd.2).2.2.2.1
              ((hpx_prob z).1 x)
        have hrhs_eq : ∑ x : Word P.M0 b.1, px z x * (g_i + bufBayesLoss P (pbuf z x i)) =
            g_i + ∑ x : Word P.M0 b.1, px z x * bufBayesLoss P (pbuf z x i) := by
          have hpt_g : ∀ x : Word P.M0 b.1,
              px z x * (g_i + bufBayesLoss P (pbuf z x i)) =
                px z x * g_i + px z x * bufBayesLoss P (pbuf z x i) := fun x => mul_add _ _ _
          rw [Finset.sum_congr rfl (fun x _ => hpt_g x), Finset.sum_add_distrib,
            ← Finset.sum_mul, (hpx_prob z).2, one_mul]
        calc
          _ ≤ ∑ x : Word P.M0 b.1, px z x * (g_i + bufBayesLoss P (pbuf z x i)) := hsum_le
          _ = g_i + ∑ x : Word P.M0 b.1, px z x * bufBayesLoss P (pbuf z x i) := hrhs_eq
          _ ≤ g_i + bufBayesLoss P q_buf := add_le_add le_rfl hcon
      have hsplit_sum : ∑ x : Word P.M0 b.1, px z x *
          (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            permTestJp P (pbuf z x i)) =
          thetaBar z i * (g_i - permTestCmain P) +
            ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestJp P (pbuf z x i)) := by
        have hpt : ∀ x : Word P.M0 b.1,
            px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) + permTestJp P (pbuf z x i)) =
            (px z x * permTestTheta P (pbuf z x i)) * (g_i - permTestCmain P) +
              px z x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i)) :=
          fun x => by ring
        rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul]
      have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
      have hmin_le1 : permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) ≤
          ∑ x : Word P.M0 b.1, px z x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
        have heq : ∑ x : Word P.M0 b.1, px z x * ((1 - permTestTheta P (pbuf z x i)) *
            permTestH0 P) = permTestH0 P * (1 - thetaBar z i) := by
          have hpt : ∀ x : Word P.M0 b.1,
              px z x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) =
              permTestH0 P * (px z x - px z x * permTestTheta P (pbuf z x i)) := fun x => by ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
            (hpx_prob z).2]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hH0_nn
      have hmin_le2 : permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) ≤
          ∑ x : Word P.M0 b.1, px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
        have heq : ∑ x : Word P.M0 b.1, px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
            permTestH0 P * thetaBar z i := by
          have hpt : ∀ x : Word P.M0 b.1,
              px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
              permTestH0 P * (px z x * permTestTheta P (pbuf z x i)) := fun x => by ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hH0_nn
      have hbr2_real : ∑ x : Word P.M0 b.1, px z x *
          (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
          (P.P0 : ℝ) := by
        calc
          ∑ x : Word P.M0 b.1, px z x * _ ≤ ∑ x : Word P.M0 b.1, px z x * (P.P0 : ℝ) := by
              refine Finset.sum_le_sum (fun x _ => ?_)
              by_cases hx : px z x = 0
              · simp [hx]
              · exact mul_le_mul_of_nonneg_left
                  (permTest_buf_branches P (hpbuf_prob z x i hx) hg_bnd.1 hg_bnd.2).2.2.2.2
                  ((hpx_prob z).1 x)
          _ = (P.P0 : ℝ) := by rw [← Finset.sum_mul, (hpx_prob z).2, one_mul]
      set t1 : ℝ := thetaBar z i * (g_i - permTestCmain P)
      set t2 : ℝ := permTestH0 P * min (thetaBar z i) (1 - thetaBar z i)
      set t3 : ℝ := ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
        permTestJp P (pbuf z x i))
      have hle_a : t1 + t2 + t3 ≤ g_i + bufBayesLoss P q_buf := by
        have hsum1 : ∑ x : Word P.M0 b.1, px z x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) =
            (∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestJp P (pbuf z x i))) +
            ∑ x : Word P.M0 b.1, px z x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => by ring)
        set sA : ℝ := ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
          permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) + permTestJp P (pbuf z x i))
        set sE1 : ℝ := ∑ x : Word P.M0 b.1,
          px z x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P)
        change sA = t1 + t3 at hsplit_sum
        change t2 ≤ sE1 at hmin_le1
        have h1 : t1 + t2 + t3 ≤ sA + sE1 := by
          rw [hsplit_sum]
          calc
            t1 + t2 + t3 = (t1 + t3) + t2 := by ring
            _ ≤ (t1 + t3) + sE1 := add_le_add le_rfl hmin_le1
        rw [← hsum1] at h1
        exact h1.trans hbr1
      have hle_b : t1 + t2 + t3 ≤ (P.P0 : ℝ) := by
        have hsum2 : ∑ x : Word P.M0 b.1, px z x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) =
            (∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestJp P (pbuf z x i))) +
            ∑ x : Word P.M0 b.1, px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => by ring)
        set sA : ℝ := ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
          permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) + permTestJp P (pbuf z x i))
        set sE2 : ℝ := ∑ x : Word P.M0 b.1, px z x * (permTestTheta P (pbuf z x i) * permTestH0 P)
        change sA = t1 + t3 at hsplit_sum
        change t2 ≤ sE2 at hmin_le2
        have h2 : t1 + t2 + t3 ≤ sA + sE2 := by
          rw [hsplit_sum]
          calc
            t1 + t2 + t3 = (t1 + t3) + t2 := by ring
            _ ≤ (t1 + t3) + sE2 := add_le_add le_rfl hmin_le2
        rw [← hsum2] at h2
        exact h2.trans hbr2_real
      rw [← hq_main_eq]
      exact le_trans (le_min hle_b hle_a) hg_low
    have hsum_coord := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h_coord i)
    rw [Finset.sum_add_distrib] at hsum_coord
    have hsum_lp : ∑ i : Fin b.1, ∑ x : Word P.M0 b.1,
        px z x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i)) =
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
          (b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P)) + gammaBuf z := by
      rw [Finset.sum_comm]
      dsimp [gammaBuf]
      have hpt : ∀ x : Word P.M0 b.1, (∑ i : Fin b.1,
          px z x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i))) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
            px z x * ((b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P))) +
            px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i) := by
        intro x
        have hsum_c : ∀ c : ℝ, (∑ _i : Fin b.1, c) = (b.1 : ℝ) * c := fun c => by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        unfold permTestLp
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hsum_c]
        ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, (hpx_prob z).2, one_mul]
    have hCm_sub : permTestCmain P - log2 (gibbsBufZ P) = (P.P0 : ℝ) - log2 (P.N_buf : ℝ) := by
      unfold permTestCb at hCm
      linarith [hCm.2.2]
    rw [hsum_lp, hCm_sub, ← Finset.mul_sum] at hsum_coord
    linarith
  have havg := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hsingle_z z) (hw.1 z))
  have hw_cst : ∀ c : ℝ, ∑ z : ι, w z * c = c := fun c => by
    rw [← Finset.sum_mul, hw.2, one_mul]
  have hrhs_eq : ∑ z : ι, w z *
      (shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        (b.1 : ℝ) * (P.P0 : ℝ) +
        (P.denom : ℝ) * ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1,
          if u i = x then μ z u else 0)) =
      (∑ z : ι, w z * shannonEntropy (px z)) - (∑ z : ι, w z * shannonEntropy (μ z)) +
      (∑ z : ι, w z * ((b.1 : ℝ) * log2 (P.N_buf : ℝ))) -
      (∑ z : ι, w z * ((b.1 : ℝ) * (P.P0 : ℝ))) +
      ∑ z : ι, w z * ((P.denom : ℝ) * ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1,
        if u i = x then μ z u else 0)) := by
    have hpt_r : ∀ z : ι, w z *
        (shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
          (b.1 : ℝ) * (P.P0 : ℝ) +
          (P.denom : ℝ) * ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1,
            if u i = x then μ z u else 0)) =
        w z * shannonEntropy (px z) - w z * shannonEntropy (μ z) +
          w z * ((b.1 : ℝ) * log2 (P.N_buf : ℝ)) - w z * ((b.1 : ℝ) * (P.P0 : ℝ)) +
          w z * ((P.denom : ℝ) * ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1,
            if u i = x then μ z u else 0)) := fun z => by ring
    rw [Finset.sum_congr rfl (fun z _ => hpt_r z), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrhs_eq, hw_cst, hw_cst] at havg
  have hX_eq : (P.M : ℝ) = (P.M0 : ℝ) * (P.N_buf : ℝ) := by
    rw [heq_X]; push_cast; rfl
  have hlogX : log2 (P.M : ℝ) = log2 (P.M0 : ℝ) + log2 (P.N_buf : ℝ) := by
    rw [hX_eq, log2_mul_pos (Nat.cast_pos.mpr hM0_pos) (Nat.cast_pos.mpr hN_pos)]
  have hcost_mul : ∑ z : ι, w z * ((P.denom : ℝ) *
      ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1, if u i = x then μ z u else 0)) ≤
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) := by
    have heq : ∑ z : ι, w z * ((P.denom : ℝ) *
        ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1, if u i = x then μ z u else 0)) =
        (P.denom : ℝ) * ∑ z : ι, w z *
          ∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1, if u i = x then μ z u else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => by ring)
    rw [heq]
    exact mul_le_mul_of_nonneg_left h_cost hden_pos.le
  have hdenD : (P.denom : ℝ) * (D : ℝ) = (P.P0 : ℝ) - (rt : ℝ) := by
    have h1 : (P.denom : ℝ) = ((P.P0 : ℝ) - (P.rt : ℝ)) / (P.D : ℝ) := by
      unfold CompilerParams.denom; push_cast; rfl
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    rw [h1, hP_exact.1, hP_exact.2.2]
    field_simp [hD_posR.ne']
  have hden_lim : (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
      -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
    calc
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
          (b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ)) - (b.1 : ℝ) * (P.P0 : ℝ) +
            (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by ring
      _ = -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
          rw [hdenD]; ring
  rw [hlogX, mul_add] at h_rate
  exact ⟨hgammaCorr_nn, hgammaBuf_nn, by linarith⟩

private lemma permTest_eq_6_1 (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hμ : ∀ z, IsProbDist (μ z))
    {D_lim K_bound : ℝ} (hK_pos : 0 < K_bound)
    (h_cost : ∑ z : ι, w z *
      (∑ i : Fin b.1, g (permTestToLossTable T D r0 rt)
        (fun x => ∑ u : Word (permTestToLossTable T D r0 rt).X b.1,
          if u i = x then μ z u else 0)) ≤ (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let P := compilerParamsOf T D r0 rt
    let L := permTestToLossTable T D r0 rt
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let thetaBar : ι → Fin b.1 → ℝ := fun z i =>
      ∑ x : Word P.M0 b.1, px z x * permTestTheta P (pbuf z x i)
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (∀ z, 0 ≤ gammaCorr z) ∧
    (∀ z, 0 ≤ gammaBuf z) ∧
    ∑ z : ι, w z * ((∑ i : Fin b.1,
        (thetaBar z i * (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0) -
          permTestCmain P) +
        permTestH0 P * min (thetaBar z i) (1 - thetaBar z i))) + gammaCorr z + gammaBuf z) ≤
      (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) +
        (log2 K_bound - (b.1 : ℝ) * (rt : ℝ)) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
  intro P L eMB px pbuf thetaBar gammaCorr gammaBuf
  exact permTest_eq_6_1_aux T P (g L) hD0 (compilerParamsOf_exact (T := T) hD0 hD1 hr0 hrt1 hrt2)
    rfl rfl rfl (fun q_i hq_i => permTest_g_lower_split T hD0 hD1 hr0 hrt1 hrt2 hq_i)
    b w hw μ hμ h_cost h_rate

/-! ### Soundness Module 6B: Two-Copy Coupling, History Correlation `3/4` & Eq. (6.2) -/

private lemma permTest_eq_6_1_ensemble_aux (T : PermTest) (P : CompilerParams)
    (gL : (Fin P.M → ℝ) → ℝ) {D r0 rt : ℚ} (hD0 : 0 < D)
    (hP_exact : P.D = D ∧ P.r0 = r0 ∧ P.rt = rt)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (hg_split : ∀ (q_i : Fin P.M → ℝ), IsProbDist q_i →
      let q_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
        q_i ⟨m.1 * P.N_buf + y.1, by
          change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      let q_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
        q_i ⟨m.1 * P.N_buf + y.1, by
          change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      min (P.P0 : ℝ) (mainG T P q_main + bufBayesLoss P q_buf) ≤ (P.denom : ℝ) * gL q_i)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word P.M b.1 → ℝ) (hμ : ∀ z, IsProbDist (μ z))
    (l : ι → Word P.M b.1 → ℝ)
    (hl_le : ∀ z (μ' : Word P.M b.1 → ℝ), IsProbDist μ' →
      (∑ i : Fin b.1, gL (fun x => ∑ u : Word P.M b.1, if u i = x then μ' u else 0)) ≤
        ∑ u : Word P.M b.1, μ' u * l z u)
    (κ : ι → Type*) [∀ z, Fintype (κ z)] [∀ z, Nonempty (κ z)]
    (lam : ∀ z, κ z → ℝ) (hlam : ∀ z, IsProbDist (lam z))
    (nu : ∀ z, κ z → Word P.M0 b.1 → ℝ) (hnu : ∀ z α, IsProbDist (nu z α))
    (hmean : ∀ z x, ∑ α : κ z, lam z α * nu z α x =
      margLeft (fun xy => μ z ((permTestMainEquivBuf P b.1).symm xy)) x)
    {D_lim K_bound : ℝ}
    (h_cost : ∑ z : ι, w z * ∑ u : Word P.M b.1, μ z u * l z u ≤ (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 (P.M : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let thetaBar : ∀ z, κ z → Fin b.1 → ℝ := fun z α i =>
      ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (∀ z, 0 ≤ gammaCorr z) ∧
    (∀ z, 0 ≤ gammaBuf z) ∧
    ∑ z : ι, w z *
      ((∑ α : κ z, lam z α * ∑ i : Fin b.1,
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i))) +
        gammaCorr z + gammaBuf z) ≤
      (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) +
        (log2 K_bound - (b.1 : ℝ) * (rt : ℝ)) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
  intro eMB px pbuf thetaBar gammaCorr gammaBuf
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  have heq_X : P.M = P.M0 * P.N_buf := rfl
  have hCm := permTestCmain_bounds P
  have hCb := permTestCb_bounds P
  have hfst_val : ∀ (u : Word P.M b.1) (i : Fin b.1),
      ((eMB u).1 i).1 = (u i).1 / P.N_buf := fun u i =>
    permTestMainEquivBuf_fst_val P b.1 u i
  have hsnd_val : ∀ (u : Word P.M b.1) (i : Fin b.1),
      ((eMB u).2 i).1 = (u i).1 % P.N_buf := fun u i =>
    permTestMainEquivBuf_snd_val P b.1 u i
  have sum_eMB_eq : ∀ (f : Word P.M b.1 → ℝ),
      (∑ u : Word P.M b.1, f u) =
        ∑ x : Word P.M0 b.1, ∑ v : Word P.N_buf b.1, f (eMB.symm (x, v)) := fun f =>
    (Fintype.sum_equiv eMB f (fun xy => f (eMB.symm xy)) (fun u => by
      have h : eMB.symm (eMB u) = u := eMB.symm_apply_apply u
      rw [h])).trans (Fintype.sum_prod_type (f := fun xy => f (eMB.symm xy)))
  have hjoint : ∀ z : ι, IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 =>
      μ z (eMB.symm xy)) := fun z => by
    refine ⟨fun xy => (hμ z).1 _, ?_⟩
    exact (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans (hμ z).2
  have hpx_prob : ∀ z : ι, IsProbDist (px z) := fun z => margLeft_isProbDist (hjoint z)
  have hpbuf_prob : ∀ z x i, px z x ≠ 0 → IsProbDist (pbuf z x i) := fun z x i hx =>
    marginal_isProbDist (condProb_isProbDist (hjoint z) hx) i
  have hnu_px0 : ∀ z α, lam z α ≠ 0 → ∀ x, px z x = 0 → nu z α x = 0 := by
    intro z α hlam_ne x hpx0
    by_contra hnu_ne
    have hlam_pos : 0 < lam z α := lt_of_le_of_ne ((hlam z).1 α) (Ne.symm hlam_ne)
    have hnu_pos : 0 < nu z α x := lt_of_le_of_ne ((hnu z α).1 x) (Ne.symm hnu_ne)
    have hle : lam z α * nu z α x ≤ ∑ α' : κ z, lam z α' * nu z α' x :=
      Finset.single_le_sum (fun α' _ => mul_nonneg ((hlam z).1 α') ((hnu z α').1 x))
        (Finset.mem_univ α)
    have heq : ∑ α' : κ z, lam z α' * nu z α' x = px z x := hmean z x
    have hmul_pos : 0 < lam z α * nu z α x := mul_pos hlam_pos hnu_pos
    linarith
  have hgammaCorr_nn : ∀ z : ι, 0 ≤ gammaCorr z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => ?_)
    by_cases hx : px z x = 0
    · simp [hx]
    · refine mul_nonneg ((hpx_prob z).1 x) (sub_nonneg.mpr ?_)
      exact shannonEntropy_word_le_sum_marginals b.1 (condProb_isProbDist (hjoint z) hx)
  have hgammaBuf_nn : ∀ z : ι, 0 ≤ gammaBuf z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => ?_)
    by_cases hx : px z x = 0
    · simp [hx]
    · refine mul_nonneg ((hpx_prob z).1 x) (Finset.sum_nonneg (fun i _ => ?_))
      have hbr := permTest_buf_branches P (hpbuf_prob z x i hx)
        (g_val := 0) le_rfl (by positivity)
      unfold permTestJp
      have hθ01 : 0 ≤ 1 - permTestTheta P (pbuf z x i) := by
        unfold permTestTheta; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (by norm_num) hθ01) (sub_nonneg.mpr hbr.2.1)
  -- Lift each `nu z α` using `condProb (μ z)`
  let μ_lift : ∀ z, κ z → Word P.M b.1 → ℝ := fun z α u =>
    nu z α (eMB u).1 * condProb (fun xy => μ z (eMB.symm xy)) (eMB u).1 (eMB u).2
  have hμ_lift_prob : ∀ z α, lam z α ≠ 0 → IsProbDist (μ_lift z α) := by
    intro z α hlam_ne
    refine ⟨fun u => ?_, ?_⟩
    · have h1 := (hnu z α).1 (eMB u).1
      by_cases hx : px z (eMB u).1 = 0
      · dsimp [px] at hx; simp [μ_lift, condProb, hx]
      · exact mul_nonneg h1 ((condProb_isProbDist (hjoint z) hx).1 _)
    · rw [sum_eMB_eq]
      have hpt : ∀ x : Word P.M0 b.1,
          (∑ v : Word P.N_buf b.1, μ_lift z α (eMB.symm (x, v))) = nu z α x := by
        intro x
        have hstep : ∀ v : Word P.N_buf b.1,
            μ_lift z α (eMB.symm (x, v)) =
              nu z α x * condProb (fun xy => μ z (eMB.symm xy)) x v := fun v => by
          have happly : eMB (eMB.symm (x, v)) = (x, v) := eMB.apply_symm_apply (x, v)
          dsimp [μ_lift]
          rw [happly]
        rw [Finset.sum_congr rfl (fun v _ => hstep v), ← Finset.mul_sum]
        by_cases hx : px z x = 0
        · rw [hnu_px0 z α hlam_ne x hx, zero_mul]
        · rw [(condProb_isProbDist (hjoint z) hx).2, mul_one]
      rw [Finset.sum_congr rfl (fun x _ => hpt x), (hnu z α).2]
  have hμ_lift_mean : ∀ z u, ∑ α : κ z, lam z α * μ_lift z α u = μ z u := by
    intro z u
    dsimp [μ_lift]
    have hpt : ∀ α : κ z,
        lam z α * (nu z α (eMB u).1 * condProb (fun xy => μ z (eMB.symm xy)) (eMB u).1 (eMB u).2) =
        (lam z α * nu z α (eMB u).1) *
          condProb (fun xy => μ z (eMB.symm xy)) (eMB u).1 (eMB u).2 := fun α => by ring
    rw [Finset.sum_congr rfl (fun α _ => hpt α), ← Finset.sum_mul, hmean z (eMB u).1]
    have hml_eq : margLeft (fun xy => μ z (eMB.symm xy)) (eMB u).1 = px z (eMB u).1 := rfl
    rw [hml_eq]
    by_cases hx : px z (eMB u).1 = 0
    · have h0 : μ z u = 0 := by
        have hmem := Finset.single_le_sum (fun v _ => (hμ z).1 (eMB.symm ((eMB u).1, v)))
          (Finset.mem_univ (eMB u).2)
        have hsymm : eMB.symm (eMB u) = u := eMB.symm_apply_apply u
        rw [hsymm] at hmem
        change μ z u ≤ px z (eMB u).1 at hmem
        linarith [(hμ z).1 u]
      rw [hx, zero_mul, h0]
    · dsimp [condProb]
      rw [hml_eq]
      simp only [hx, ↓reduceIte]
      have hsymm : eMB.symm (eMB u) = u := eMB.symm_apply_apply u
      rw [hsymm]
      exact mul_div_cancel₀ _ hx
  have hsingle_z : ∀ z : ι,
      (∑ α : κ z, lam z α * ∑ i : Fin b.1,
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i))) +
        gammaCorr z + gammaBuf z ≤
      shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        (b.1 : ℝ) * (P.P0 : ℝ) +
        (P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u := by
    intro z
    have hH_mu : shannonEntropy (μ z) = shannonEntropy (px z) +
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          gammaCorr z := by
      have hinv := shannonEntropy_equiv_invariant eMB.symm (μ z)
      have hch := entropy_chain_rule (hjoint z)
      change shannonEntropy (fun xy => μ z (eMB.symm xy)) = shannonEntropy (μ z) at hinv
      rw [hinv] at hch
      have heq_px : margLeft (fun xy => μ z (eMB.symm xy)) = px z := rfl
      rw [heq_px] at hch
      dsimp [gammaCorr]
      rw [hch]
      have hpt : ∀ x : Word P.M0 b.1,
          px z x * shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
            px z x * ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
              shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x)) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib]
      ring
    have hα_bound : ∀ α : κ z, lam z α ≠ 0 →
        ∑ i : Fin b.1,
          (thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
           ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
             permTestJp P (pbuf z x i))) ≤
        (P.denom : ℝ) * ∑ u : Word P.M b.1, μ_lift z α u * l z u := by
      intro α hlam_ne
      have h_coord : ∀ i : Fin b.1,
          thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
           ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
             permTestJp P (pbuf z x i)) ≤
          (P.denom : ℝ) * gL (fun x => ∑ u : Word P.M b.1,
            if u i = x then μ_lift z α u else 0) := by
        intro i
        let q_i : Fin P.M → ℝ := fun x => ∑ u : Word P.M b.1, if u i = x then μ_lift z α u else 0
        have hq_i_prob : IsProbDist q_i := marginal_isProbDist (hμ_lift_prob z α hlam_ne) i
        let q_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
          q_i ⟨m.1 * P.N_buf + y.1, by
            rw [heq_X]
            calc
              m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
              _ = (m.1 + 1) * P.N_buf := by ring
              _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
        let q_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
          q_i ⟨m.1 * P.N_buf + y.1, by
            rw [heq_X]
            calc
              m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
              _ = (m.1 + 1) * P.N_buf := by ring
              _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
        have hq_main_eq : q_main = fun m =>
            ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0 := by
          ext m
          dsimp [q_main, q_i]
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word P.M b.1,
              (∑ y : Fin P.N_buf, if u i = ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ_lift z α u else 0) =
              if (eMB u).1 i = m then μ_lift z α u else 0 := by
            intro u
            by_cases hxi : (eMB u).1 i = m
            · simp only [hxi, ↓reduceIte]
              have hu_eq : u i = ⟨m.1 * P.N_buf + ((eMB u).2 i).1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + ((eMB u).2 i).1 < m.1 * P.N_buf + P.N_buf :=
                    Nat.add_lt_add_left ((eMB u).2 i).2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                ext
                dsimp only
                have hxi_v : (u i).1 / P.N_buf = m.1 := by
                  rw [← hfst_val u i, hxi]
                rw [← hxi_v, hsnd_val u i, mul_comm, Nat.div_add_mod]
              rw [Finset.sum_eq_single ((eMB u).2 i)]
              · simp [hu_eq]
              · intro y _ hy
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  rw [heq_X]
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq; apply hy; ext
                  have hval := congrArg Fin.val heq
                  dsimp only at hval
                  rw [hsnd_val u i, hval, add_comm, mul_comm,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hxi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun y _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq; apply hxi; ext
                have hval := congrArg Fin.val heq
                dsimp only at hval
                rw [hfst_val u i, hval, add_comm, mul_comm,
                  Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt y.2, zero_add]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u), sum_eMB_eq]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have happly : ∀ v : Word P.N_buf b.1, (eMB (eMB.symm (x, v))).1 = x := fun v =>
            congrArg Prod.fst (eMB.apply_symm_apply (x, v))
          by_cases hxi : x i = m
          · have hsum_v : (∑ v : Word P.N_buf b.1,
                if (eMB (eMB.symm (x, v))).1 i = m then μ_lift z α (eMB.symm (x, v)) else 0) =
                nu z α x := by
              have hpt_v : ∀ v : Word P.N_buf b.1,
                  (if (eMB (eMB.symm (x, v))).1 i = m then
                    μ_lift z α (eMB.symm (x, v)) else 0) =
                  nu z α x * condProb (fun xy => μ z (eMB.symm xy)) x v := fun v => by
                have happly_full : eMB (eMB.symm (x, v)) = (x, v) := eMB.apply_symm_apply (x, v)
                dsimp [μ_lift]
                rw [happly_full]
                simp [hxi]
              rw [Finset.sum_congr rfl (fun v _ => hpt_v v), ← Finset.mul_sum]
              by_cases hx : px z x = 0
              · rw [hnu_px0 z α hlam_ne x hx, zero_mul]
              · rw [(condProb_isProbDist (hjoint z) hx).2, mul_one]
            rw [hsum_v]
            simp [hxi]
          · simp only [hxi, ↓reduceIte]
            refine Finset.sum_eq_zero (fun v _ => ?_)
            rw [happly v]
            simp [hxi]
        have hq_buf_eq : q_buf = fun y => ∑ x : Word P.M0 b.1, nu z α x * pbuf z x i y := by
          ext y
          dsimp [q_buf, q_i, pbuf]
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word P.M b.1,
              (∑ m : Fin P.M0, if u i = ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ_lift z α u else 0) =
              if (eMB u).2 i = y then μ_lift z α u else 0 := by
            intro u
            by_cases hyi : (eMB u).2 i = y
            · simp only [hyi, ↓reduceIte]
              rw [Finset.sum_eq_single ((eMB u).1 i)]
              · have heq : u i = ⟨((eMB u).1 i).1 * P.N_buf + y.1, by
                  rw [heq_X]
                  calc
                    ((eMB u).1 i).1 * P.N_buf + y.1 < ((eMB u).1 i).1 * P.N_buf + P.N_buf :=
                      Nat.add_lt_add_left y.2 _
                    _ = (((eMB u).1 i).1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ ((eMB u).1 i).2⟩ := by
                  ext
                  dsimp only
                  have hyi_v : (u i).1 % P.N_buf = y.1 := by
                    rw [← hsnd_val u i, hyi]
                  rw [← hyi_v, hfst_val u i, mul_comm, Nat.div_add_mod]
                simp [heq]
              · intro m _ hm_ne
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  rw [heq_X]
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq; apply hm_ne; ext
                  have hval := congrArg Fin.val heq
                  dsimp only at hval
                  rw [hfst_val u i, hval, add_comm, mul_comm,
                    Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt y.2, zero_add]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hyi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun m _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                rw [heq_X]
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq; apply hyi; ext
                have hval := congrArg Fin.val heq
                dsimp only at hval
                rw [hsnd_val u i, hval, add_comm, mul_comm,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u), sum_eMB_eq]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          have happly : eMB (eMB.symm (x, v)) = (x, v) := eMB.apply_symm_apply (x, v)
          dsimp [μ_lift]
          rw [happly]
          by_cases hv : v i = y
          · simp [hv]
          · simp [hv]
        have hg_low := hg_split q_i hq_i_prob
        dsimp only at hg_low
        change min (P.P0 : ℝ) (mainG T P q_main + bufBayesLoss P q_buf) ≤ (P.denom : ℝ) * gL q_i
          at hg_low
        have hqm_prob : IsProbDist q_main := by
          rw [hq_main_eq]; exact marginal_isProbDist (hnu z α) i
        have hg_bnd := mainG_bounds T P hm hn hr hqm_prob
        let g_i : ℝ := mainG T P q_main
        have hcon : ∑ x : Word P.M0 b.1, nu z α x * bufBayesLoss P (pbuf z x i) ≤
            bufBayesLoss P q_buf := by
          rw [hq_buf_eq]
          exact bufBayesLoss_concave (nu z α) (hnu z α) (fun x => pbuf z x i)
        have hbr1 : ∑ x : Word P.M0 b.1, nu z α x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
            g_i + bufBayesLoss P q_buf := by
          have hsum_le : ∑ x : Word P.M0 b.1, nu z α x *
              (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
              ∑ x : Word P.M0 b.1, nu z α x * (g_i + bufBayesLoss P (pbuf z x i)) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            by_cases hnx : nu z α x = 0
            · simp [hnx]
            · have hpx_ne : px z x ≠ 0 := fun h0 => hnx (hnu_px0 z α hlam_ne x h0)
              exact mul_le_mul_of_nonneg_left
                (permTest_buf_branches P (hpbuf_prob z x i hpx_ne) hg_bnd.1 hg_bnd.2).2.2.2.1
                ((hnu z α).1 x)
          have hrhs_eq : ∑ x : Word P.M0 b.1, nu z α x * (g_i + bufBayesLoss P (pbuf z x i)) =
              g_i + ∑ x : Word P.M0 b.1, nu z α x * bufBayesLoss P (pbuf z x i) := by
            have hpt_g : ∀ x : Word P.M0 b.1,
                nu z α x * (g_i + bufBayesLoss P (pbuf z x i)) =
                  nu z α x * g_i + nu z α x * bufBayesLoss P (pbuf z x i) :=
              fun x => mul_add _ _ _
            rw [Finset.sum_congr rfl (fun x _ => hpt_g x), Finset.sum_add_distrib,
              ← Finset.sum_mul, (hnu z α).2, one_mul]
          exact hsum_le.trans (hrhs_eq.symm ▸ add_le_add le_rfl hcon)
        have hbr2_real : ∑ x : Word P.M0 b.1, nu z α x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
            (P.P0 : ℝ) := by
          calc
            ∑ x : Word P.M0 b.1, nu z α x * _ ≤ ∑ x : Word P.M0 b.1, nu z α x * (P.P0 : ℝ) := by
                refine Finset.sum_le_sum (fun x _ => ?_)
                by_cases hnx : nu z α x = 0
                · simp [hnx]
                · have hpx_ne : px z x ≠ 0 := fun h0 => hnx (hnu_px0 z α hlam_ne x h0)
                  exact mul_le_mul_of_nonneg_left
                    (permTest_buf_branches P (hpbuf_prob z x i hpx_ne) hg_bnd.1 hg_bnd.2).2.2.2.2
                    ((hnu z α).1 x)
            _ = (P.P0 : ℝ) := by rw [← Finset.sum_mul, (hnu z α).2, one_mul]
        have hsplit_sum : ∑ x : Word P.M0 b.1, nu z α x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestJp P (pbuf z x i)) =
            thetaBar z α i * (g_i - permTestCmain P) +
              ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestJp P (pbuf z x i)) := by
          have hpt : ∀ x : Word P.M0 b.1,
              nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestJp P (pbuf z x i)) =
              (nu z α x * permTestTheta P (pbuf z x i)) * (g_i - permTestCmain P) +
                nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                  permTestJp P (pbuf z x i)) :=
            fun x => by ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul]
        have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
        have hmin_le1 : permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) ≤
            ∑ x : Word P.M0 b.1, nu z α x *
              ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
          have heq : ∑ x : Word P.M0 b.1, nu z α x * ((1 - permTestTheta P (pbuf z x i)) *
              permTestH0 P) = permTestH0 P * (1 - thetaBar z α i) := by
            have hpt : ∀ x : Word P.M0 b.1,
                nu z α x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) =
                permTestH0 P * (nu z α x - nu z α x * permTestTheta P (pbuf z x i)) :=
              fun x => by ring
            rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
              (hnu z α).2]
          rw [heq]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hH0_nn
        have hmin_le2 : permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) ≤
            ∑ x : Word P.M0 b.1, nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
          have heq : ∑ x : Word P.M0 b.1, nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
              permTestH0 P * thetaBar z α i := by
            have hpt : ∀ x : Word P.M0 b.1,
                nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
                permTestH0 P * (nu z α x * permTestTheta P (pbuf z x i)) := fun x => by ring
            rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
          rw [heq]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) hH0_nn
        set t1 : ℝ := thetaBar z α i * (g_i - permTestCmain P)
        set t2 : ℝ := permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i)
        set t3 : ℝ := ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) +
          permTestCmain P + permTestJp P (pbuf z x i))
        have hle_a : t1 + t2 + t3 ≤ g_i + bufBayesLoss P q_buf := by
          have hsum1 : ∑ x : Word P.M0 b.1, nu z α x *
              (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) =
              (∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestJp P (pbuf z x i))) +
              ∑ x : Word P.M0 b.1, nu z α x *
                ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun x _ => by ring)
          set sA : ℝ := ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) +
            permTestCmain P + permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            permTestJp P (pbuf z x i))
          set sE1 : ℝ := ∑ x : Word P.M0 b.1, nu z α x *
            ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P)
          change sA = t1 + t3 at hsplit_sum
          change t2 ≤ sE1 at hmin_le1
          have h1 : t1 + t2 + t3 ≤ sA + sE1 := by
            rw [hsplit_sum]
            calc
              t1 + t2 + t3 = (t1 + t3) + t2 := by ring
              _ ≤ (t1 + t3) + sE1 := add_le_add le_rfl hmin_le1
          rw [← hsum1] at h1
          exact h1.trans hbr1
        have hle_b : t1 + t2 + t3 ≤ (P.P0 : ℝ) := by
          have hsum2 : ∑ x : Word P.M0 b.1, nu z α x *
              (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) =
              (∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestJp P (pbuf z x i))) +
              ∑ x : Word P.M0 b.1, nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun x _ => by ring)
          set sA : ℝ := ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) +
            permTestCmain P + permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            permTestJp P (pbuf z x i))
          set sE2 : ℝ := ∑ x : Word P.M0 b.1, nu z α x *
            (permTestTheta P (pbuf z x i) * permTestH0 P)
          change sA = t1 + t3 at hsplit_sum
          change t2 ≤ sE2 at hmin_le2
          have h2 : t1 + t2 + t3 ≤ sA + sE2 := by
            rw [hsplit_sum]
            calc
              t1 + t2 + t3 = (t1 + t3) + t2 := by ring
              _ ≤ (t1 + t3) + sE2 := add_le_add le_rfl hmin_le2
          rw [← hsum2] at h2
          exact h2.trans hbr2_real
        rw [← hq_main_eq]
        exact le_trans (le_min hle_b hle_a) hg_low
      have hup := hl_le z (μ_lift z α) (hμ_lift_prob z α hlam_ne)
      have hup_mul := mul_le_mul_of_nonneg_left hup hden_pos.le
      rw [Finset.mul_sum] at hup_mul
      have hsum_c := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h_coord i)
      exact le_trans hsum_c hup_mul
    have h_l_sum : ∑ α : κ z, ∑ i : Fin b.1, lam z α * (∑ x : Word P.M0 b.1,
        nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i))) =
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
          (b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P)) + gammaBuf z := by
      have hswap : ∀ α : κ z, (∑ i : Fin b.1, lam z α * ∑ x : Word P.M0 b.1,
          nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i))) =
          ∑ x : Word P.M0 b.1, (lam z α * nu z α x) * ∑ i : Fin b.1,
            (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i)) := by
        intro α
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring))
      rw [Finset.sum_congr rfl (fun α _ => hswap α), Finset.sum_comm]
      have hpx_eq : ∀ x : Word P.M0 b.1, (∑ α : κ z, (lam z α * nu z α x) *
          ∑ i : Fin b.1, (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestJp P (pbuf z x i))) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
            px z x * ((b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P))) +
            px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i) := by
        intro x
        rw [← Finset.sum_mul, hmean z x]
        have hsum_c : ∀ c : ℝ, (∑ _i : Fin b.1, c) = (b.1 : ℝ) * c := fun c => by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        unfold permTestLp
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hsum_c]
        ring
      rw [Finset.sum_congr rfl (fun x _ => hpx_eq x), Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, (hpx_prob z).2, one_mul]
    have h_u_sum : ∑ α : κ z, lam z α *
        ((P.denom : ℝ) * ∑ u : Word P.M b.1, μ_lift z α u * l z u) =
        (P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u := by
      have hswap : ∀ α : κ z, lam z α *
          ((P.denom : ℝ) * ∑ u : Word P.M b.1, μ_lift z α u * l z u) =
          (P.denom : ℝ) * ∑ u : Word P.M b.1, (lam z α * μ_lift z α u) * l z u := by
        intro α
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => by ring)
      rw [Finset.sum_congr rfl (fun α _ => hswap α), ← Finset.mul_sum, Finset.sum_comm]
      exact congrArg ((P.denom : ℝ) * ·)
        (Finset.sum_congr rfl (fun u _ => by rw [← Finset.sum_mul, hμ_lift_mean z u]))
    have hCm_sub : permTestCmain P - log2 (gibbsBufZ P) = (P.P0 : ℝ) - log2 (P.N_buf : ℝ) := by
      unfold permTestCb at hCm
      linarith [hCm.2.2]
    have hα_split : ∑ α : κ z, (∑ i : Fin b.1, lam z α *
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
         ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
           permTestJp P (pbuf z x i)))) =
        (∑ α : κ z, lam z α * ∑ i : Fin b.1,
          (thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i))) +
        ∑ α : κ z, ∑ i : Fin b.1, lam z α * (∑ x : Word P.M0 b.1,
          nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestJp P (pbuf z x i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun α _ => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring))
    have hα_sum_add : ∑ α : κ z, ∑ i : Fin b.1, lam z α *
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
         ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
           permTestJp P (pbuf z x i))) ≤
        (P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u := by
      have h1 : ∀ α : κ z, ∑ i : Fin b.1, lam z α *
          (thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
           ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
             permTestJp P (pbuf z x i))) ≤
          lam z α * ((P.denom : ℝ) * ∑ u : Word P.M b.1, μ_lift z α u * l z u) := by
        intro α
        by_cases hlam_ne : lam z α = 0
        · simp [hlam_ne]
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hα_bound α hlam_ne) ((hlam z).1 α)
      have h2 := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => h1 α)
      rwa [h_u_sum] at h2
    rw [hα_split, h_l_sum, hCm_sub] at hα_sum_add
    linarith
  have havg := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hsingle_z z) (hw.1 z))
  have hw_cst : ∀ c : ℝ, ∑ z : ι, w z * c = c := fun c => by
    rw [← Finset.sum_mul, hw.2, one_mul]
  have hrhs_eq : ∑ z : ι, w z *
      (shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        (b.1 : ℝ) * (P.P0 : ℝ) +
        (P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u) =
      (∑ z : ι, w z * shannonEntropy (px z)) - (∑ z : ι, w z * shannonEntropy (μ z)) +
      (∑ z : ι, w z * ((b.1 : ℝ) * log2 (P.N_buf : ℝ))) -
      (∑ z : ι, w z * ((b.1 : ℝ) * (P.P0 : ℝ))) +
      ∑ z : ι, w z * ((P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u) := by
    have hpt_r : ∀ z : ι, w z *
        (shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
          (b.1 : ℝ) * (P.P0 : ℝ) +
          (P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u) =
        w z * shannonEntropy (px z) - w z * shannonEntropy (μ z) +
          w z * ((b.1 : ℝ) * log2 (P.N_buf : ℝ)) - w z * ((b.1 : ℝ) * (P.P0 : ℝ)) +
          w z * ((P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u) := fun z => by ring
    rw [Finset.sum_congr rfl (fun z _ => hpt_r z), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrhs_eq, hw_cst, hw_cst] at havg
  have hX_eq : (P.M : ℝ) = (P.M0 : ℝ) * (P.N_buf : ℝ) := by
    rw [heq_X]; push_cast; rfl
  have hlogX : log2 (P.M : ℝ) = log2 (P.M0 : ℝ) + log2 (P.N_buf : ℝ) := by
    rw [hX_eq, log2_mul_pos (Nat.cast_pos.mpr hM0_pos) (Nat.cast_pos.mpr hN_pos)]
  have hcost_mul : ∑ z : ι, w z * ((P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u) ≤
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) := by
    have heq : ∑ z : ι, w z * ((P.denom : ℝ) * ∑ u : Word P.M b.1, μ z u * l z u) =
        (P.denom : ℝ) * ∑ z : ι, w z * ∑ u : Word P.M b.1, μ z u * l z u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
    rw [heq]
    exact mul_le_mul_of_nonneg_left h_cost hden_pos.le
  have hdenD : (P.denom : ℝ) * (D : ℝ) = (P.P0 : ℝ) - (rt : ℝ) := by
    have h1 : (P.denom : ℝ) = ((P.P0 : ℝ) - (P.rt : ℝ)) / (P.D : ℝ) := by
      unfold CompilerParams.denom; push_cast; rfl
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    rw [h1, hP_exact.1, hP_exact.2.2]
    field_simp [hD_posR.ne']
  have hden_lim : (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
      -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
    calc
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
          (b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ)) - (b.1 : ℝ) * (P.P0 : ℝ) +
            (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by ring
      _ = -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
          rw [hdenD]; ring
  rw [hlogX, mul_add] at h_rate
  exact ⟨hgammaCorr_nn, hgammaBuf_nn, by linarith⟩

lemma permTest_eq_6_1_ensemble (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hμ : ∀ z, IsProbDist (μ z))
    (l : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hl : ∀ z, IsUpperVector (permTestToLossTable T D r0 rt) b (l z))
    (κ : ι → Type*) [∀ z, Fintype (κ z)] [∀ z, Nonempty (κ z)]
    (lam : ∀ z, κ z → ℝ) (hlam : ∀ z, IsProbDist (lam z))
    (nu : ∀ z, κ z → Word (compilerParamsOf T D r0 rt).M0 b.1 → ℝ)
    (hnu : ∀ z α, IsProbDist (nu z α))
    (hmean : ∀ z x, ∑ α : κ z, lam z α * nu z α x =
      margLeft (fun xy => μ z ((permTestMainEquivBuf (compilerParamsOf T D r0 rt) b.1).symm xy)) x)
    {D_lim K_bound : ℝ} (hK_pos : 0 < K_bound)
    (h_cost : ∑ z : ι, w z *
      ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ z u * l z u ≤ (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let P := compilerParamsOf T D r0 rt
    let L := permTestToLossTable T D r0 rt
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let thetaBar : ∀ z, κ z → Fin b.1 → ℝ := fun z α i =>
      ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (∀ z, 0 ≤ gammaCorr z) ∧
    (∀ z, 0 ≤ gammaBuf z) ∧
    ∑ z : ι, w z *
      ((∑ α : κ z, lam z α * ∑ i : Fin b.1,
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i))) +
        gammaCorr z + gammaBuf z) ≤
      (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) +
        (log2 K_bound - (b.1 : ℝ) * (rt : ℝ)) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
  intro P L eMB px pbuf thetaBar gammaCorr gammaBuf
  exact permTest_eq_6_1_ensemble_aux T P (g L) hD0
    (compilerParamsOf_exact (T := T) hD0 hD1 hr0 hrt1 hrt2) rfl rfl rfl
    (fun q_i hq_i => permTest_g_lower_split T hD0 hD1 hr0 hrt1 hrt2 hq_i)
    b w hw μ hμ l (fun z μ' hμ' => (hl z).2.2 μ' hμ') κ lam hlam nu hnu hmean h_cost h_rate

lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  let A : ℝ := ∑ i ∈ s, f i ^ 2
  let B : ℝ := ∑ i ∈ s, f i * g i
  let C : ℝ := ∑ i ∈ s, g i ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hsum_nn : 0 ≤ ∑ i ∈ s, (f i * t - g i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hcomp : ∑ i ∈ s, (f i * t - g i) ^ 2 = A * t ^ 2 - 2 * B * t + C := by
      have hpt : ∀ i ∈ s, (f i * t - g i) ^ 2 =
          f i ^ 2 * t ^ 2 - (2 * t) * (f i * g i) + g i ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [A, B, C]; ring
    linarith
  by_cases hA0 : A = 0
  · have hf0 : ∀ i ∈ s, f i = 0 := fun i hi => by
      have hsq : f i ^ 2 ≤ A := Finset.single_le_sum (fun j _ => sq_nonneg (f j)) hi
      have hsq0 : f i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hB0 : B = 0 := Finset.sum_eq_zero (fun i hi => by simp [hf0 i hi])
    rw [show (∑ i ∈ s, f i * g i) = B from rfl,
      show (∑ i ∈ s, f i ^ 2) = A from rfl, hB0, hA0]
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hspec := hquad (B / A)
    have heq : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field [hA_pos.ne']
    rw [heq] at hspec
    have h1 : B ^ 2 / A ≤ C := sub_nonneg.mp hspec
    rw [div_le_iff₀ hA_pos] at h1
    simpa [A, B, C, mul_comm] using h1

noncomputable def probExp {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ x : α, p x * f x

noncomputable def probVar {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ x : α, p x * (f x - probExp p f) ^ 2

noncomputable def probCov {α β : Type*} [Fintype α] [Fintype β]
    (γ : α × β → ℝ) (f : α → ℝ) (g : β → ℝ) : ℝ :=
  ∑ xy : α × β, γ xy * ((f xy.1 - probExp (margLeft γ) f) * (g xy.2 - probExp (margRight γ) g))

lemma probVar_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (f : α → ℝ) : 0 ≤ probVar p f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (sq_nonneg _))

private lemma probExp_add {α : Type*} [Fintype α] (p : α → ℝ) (f g : α → ℝ) :
    probExp p (fun x => f x + g x) = probExp p f + probExp p g := by
  unfold probExp
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma probExp_const {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∑ x, p x = 1) (c : ℝ) :
    probExp p (fun _ => c) = c := by
  unfold probExp
  rw [← Finset.sum_mul, hp, one_mul]

private lemma probVar_sub_const {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∑ x, p x = 1)
    (f : α → ℝ) (c : ℝ) :
    probVar p (fun x => f x - c) = probVar p f := by
  unfold probVar
  have hexp : probExp p (fun x => f x - c) = probExp p f - c := by
    unfold probExp
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hexp]; ring_nf

private lemma probCov_sub_const {α β : Type*} [Fintype α] [Fintype β] {γ : α × β → ℝ}
    (hγ : ∑ xy, γ xy = 1) (f : α → ℝ) (g : β → ℝ) (c d : ℝ) :
    probCov γ (fun x => f x - c) (fun y => g y - d) = probCov γ f g := by
  unfold probCov
  have h1 : ∑ x : α, margLeft γ x = 1 := by
    unfold margLeft; rw [← Fintype.sum_prod_type]; exact hγ
  have h2 : ∑ y : β, margRight γ y = 1 := by
    unfold margRight; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hγ
  have he1 : probExp (margLeft γ) (fun x => f x - c) = probExp (margLeft γ) f - c := by
    unfold probExp
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  have he2 : probExp (margRight γ) (fun y => g y - d) = probExp (margRight γ) g - d := by
    unfold probExp
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h2, one_mul]
  refine Finset.sum_congr rfl (fun xy _ => ?_)
  rw [he1, he2]; ring_nf

lemma probVar_eq_exp_sq_sub_sq {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∑ x, p x = 1) (f : α → ℝ) (c : ℝ) :
    probVar p f = ∑ x : α, p x * (f x - c) ^ 2 - (probExp p (fun x => f x - c)) ^ 2 := by
  rw [← probVar_sub_const hp f c]
  unfold probVar
  set f' : α → ℝ := fun x => f x - c
  set μ : ℝ := probExp p f'
  have hpt : ∀ x : α, p x * (f' x - μ) ^ 2 =
      p x * f' x ^ 2 - 2 * μ * (p x * f' x) + μ ^ 2 * p x := fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp, mul_one]
  change ∑ x : α, p x * f' x ^ 2 - 2 * μ * μ + μ ^ 2 = _
  ring

lemma probCov_eq_exp_prod_sub {α β : Type*} [Fintype α] [Fintype β] {γ : α × β → ℝ}
    (hγ : ∑ xy, γ xy = 1) (f : α → ℝ) (g : β → ℝ) (c d : ℝ) :
    probCov γ f g = ∑ xy : α × β, γ xy * ((f xy.1 - c) * (g xy.2 - d)) -
      probExp (margLeft γ) (fun x => f x - c) * probExp (margRight γ) (fun y => g y - d) := by
  rw [← probCov_sub_const hγ f g c d]
  unfold probCov
  set f' : α → ℝ := fun x => f x - c
  set g' : β → ℝ := fun y => g y - d
  set μ1 : ℝ := probExp (margLeft γ) f'
  set μ2 : ℝ := probExp (margRight γ) g'
  have hpt : ∀ xy : α × β, γ xy * ((f' xy.1 - μ1) * (g' xy.2 - μ2)) =
      γ xy * (f' xy.1 * g' xy.2) - μ2 * (γ xy * f' xy.1) - μ1 * (γ xy * g' xy.2) +
        (μ1 * μ2) * γ xy := fun xy => by ring
  rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hγ, mul_one]
  have hsum_f : ∑ xy : α × β, γ xy * f' xy.1 = μ1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    rfl
  have hsum_g : ∑ xy : α × β, γ xy * g' xy.2 = μ2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rfl
  rw [hsum_f, hsum_g]
  ring

private lemma probCov_smul_left {α β : Type*} [Fintype α] [Fintype β] (γ : α × β → ℝ)
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) :
    probCov γ (fun x => c * f x) g = c * probCov γ f g := by
  unfold probCov probExp
  have he : ∑ x : α, margLeft γ x * (c * f x) = c * ∑ x : α, margLeft γ x * f x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [he]; conv_rhs => rw [Finset.mul_sum]
  have hpt : ∀ xy : α × β,
      γ xy * (((fun x => c * f x) xy.1 - c * ∑ x : α, margLeft γ x * f x) *
        (g xy.2 - ∑ y : β, margRight γ y * g y)) =
      c * (γ xy * ((f xy.1 - ∑ x : α, margLeft γ x * f x) *
        (g xy.2 - ∑ y : β, margRight γ y * g y))) := fun xy => by dsimp only; ring
  exact Finset.sum_congr rfl (fun xy _ => hpt xy)

private lemma probCov_smul_right {α β : Type*} [Fintype α] [Fintype β] (γ : α × β → ℝ)
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) :
    probCov γ f (fun y => c * g y) = c * probCov γ f g := by
  unfold probCov probExp
  have he : ∑ y : β, margRight γ y * (c * g y) = c * ∑ y : β, margRight γ y * g y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [he]; conv_rhs => rw [Finset.mul_sum]
  have hpt : ∀ xy : α × β,
      γ xy * ((f xy.1 - ∑ x : α, margLeft γ x * f x) *
        ((fun y => c * g y) xy.2 - c * ∑ y : β, margRight γ y * g y)) =
      c * (γ xy * ((f xy.1 - ∑ x : α, margLeft γ x * f x) *
        (g xy.2 - ∑ y : β, margRight γ y * g y))) := fun xy => by dsimp only; ring
  exact Finset.sum_congr rfl (fun xy _ => hpt xy)

private lemma probVar_smul {α : Type*} [Fintype α] (p : α → ℝ) (c : ℝ) (f : α → ℝ) :
    probVar p (fun x => c * f x) = c ^ 2 * probVar p f := by
  unfold probVar probExp
  have he : ∑ x : α, p x * (c * f x) = c * ∑ x : α, p x * f x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [he]; conv_rhs => rw [Finset.mul_sum]
  have hpt : ∀ x : α,
      p x * ((fun x => c * f x) x - c * ∑ x : α, p x * f x) ^ 2 =
      c ^ 2 * (p x * (f x - ∑ x : α, p x * f x) ^ 2) := fun x => by dsimp only; ring
  exact Finset.sum_congr rfl (fun x _ => hpt x)

lemma abs_probCov_le_sqrt {α β : Type*} [Fintype α] [Fintype β] {γ : α × β → ℝ}
    (hγ : IsProbDist γ) (f : α → ℝ) (g : β → ℝ) :
    |probCov γ f g| ≤ Real.sqrt (probVar (margLeft γ) f * probVar (margRight γ) g) := by
  have hcs := finset_cauchy_schwarz (Finset.univ : Finset (α × β))
    (fun xy => Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f))
    (fun xy => Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g))
  have hsum_fg : ∑ xy : α × β,
      (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) *
        (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) = probCov γ f g := by
    unfold probCov
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    have heq : (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) *
        (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) =
        (Real.sqrt (γ xy) * Real.sqrt (γ xy)) *
          ((f xy.1 - probExp (margLeft γ) f) * (g xy.2 - probExp (margRight γ) g)) := by ring
    rw [heq, Real.mul_self_sqrt (hγ.1 xy)]
  have hsum_f : ∑ xy : α × β,
      (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) ^ 2 = probVar (margLeft γ) f := by
    have hpt : ∀ xy : α × β, (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) ^ 2 =
        γ xy * (f xy.1 - probExp (margLeft γ) f) ^ 2 := fun xy => by
      rw [mul_pow, Real.sq_sqrt (hγ.1 xy)]
    rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type]
    unfold probVar margLeft
    refine Finset.sum_congr rfl (fun x _ => by dsimp only; rw [← Finset.sum_mul])
  have hsum_g : ∑ xy : α × β,
      (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) ^ 2 = probVar (margRight γ) g := by
    have hpt : ∀ xy : α × β, (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) ^ 2 =
        γ xy * (g xy.2 - probExp (margRight γ) g) ^ 2 := fun xy => by
      rw [mul_pow, Real.sq_sqrt (hγ.1 xy)]
    rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type, Finset.sum_comm]
    unfold probVar margRight
    refine Finset.sum_congr rfl (fun y _ => by dsimp only; rw [← Finset.sum_mul])
  rw [hsum_fg, hsum_f, hsum_g] at hcs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

private lemma indep_coupling_corr {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (f : α → ℝ) (g : β → ℝ) :
    let γ : α × β → ℝ := fun xy => p xy.1 * q xy.2
    IsProbDist γ ∧ margLeft γ = p ∧ margRight γ = q ∧ probCov γ f g = 0 := by
  intro γ
  have hγ : IsProbDist γ := ⟨fun xy => mul_nonneg (hp.1 _) (hq.1 _), by
    dsimp [γ]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hq.2, mul_one]; exact hp.2⟩
  have hml : margLeft γ = p := by
    ext x; dsimp [margLeft, γ]; rw [← Finset.mul_sum, hq.2, mul_one]
  have hmr : margRight γ = q := by
    ext y; dsimp [margRight, γ]; rw [← Finset.sum_mul, hp.2, one_mul]
  have hcov : probCov γ f g = 0 := by
    unfold probCov
    rw [hml, hmr, Fintype.sum_prod_type]
    have h1 : ∀ x : α, (∑ y : β, p x * q y *
        ((f x - probExp p f) * (g y - probExp q g))) =
        (p x * (f x - probExp p f)) * ∑ y : β, q y * (g y - probExp q g) := fun x => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    have h2 : ∑ y : β, q y * (g y - probExp q g) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
      change probExp q g - probExp q g = 0; ring
    rw [Finset.sum_eq_zero (fun x _ => by rw [h1 x, h2, mul_zero])]
  exact ⟨hγ, hml, hmr, hcov⟩

private lemma no_common_center_indep_disagree {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hno : ∀ c : α, ¬ (3 / 4 ≤ p c ∧ 3 / 4 ≤ q c)) :
    ∑ x : α, p x * q x ≤ 3 / 4 := by
  classical
  by_cases hex : ∃ c : α, 3 / 4 ≤ p c
  · obtain ⟨c, hpc⟩ := hex
    have hqc : q c < 3 / 4 := lt_of_not_ge (fun h => hno c ⟨hpc, h⟩)
    have hpc1 : p c ≤ 1 := isProbDist_le_one hp c
    have hqc0 : 0 ≤ q c := hq.1 c
    have hrest : ∑ x ∈ Finset.univ.erase c, p x * q x ≤ (1 - p c) * (1 - q c) := by
      have hp_rest : ∑ x ∈ Finset.univ.erase c, p x = 1 - p c := by
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
        linarith [hp.2]
      have hq_le : ∀ x ∈ Finset.univ.erase c, q x ≤ 1 - q c := fun x hx => by
        have hne : c ≠ x := (Finset.mem_erase.mp hx).1.symm
        have h1 := Finset.add_sum_erase Finset.univ q (Finset.mem_univ c)
        have h2 := Finset.single_le_sum (fun y _ => hq.1 y)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩)
        linarith [hq.2]
      calc
        ∑ x ∈ Finset.univ.erase c, p x * q x ≤
            ∑ x ∈ Finset.univ.erase c, p x * (1 - q c) :=
          Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hq_le x hx) (hp.1 x))
        _ = (1 - p c) * (1 - q c) := by rw [← Finset.sum_mul, hp_rest]
    rw [← Finset.add_sum_erase Finset.univ (fun x => p x * q x) (Finset.mem_univ c)]
    have hpoly : p c * q c + (1 - p c) * (1 - q c) ≤ 3 / 4 := by
      nlinarith
    linarith
  · have hp_le : ∀ x : α, p x ≤ 3 / 4 := fun x =>
      le_of_lt (lt_of_not_ge (fun h => hex ⟨x, h⟩))
    calc
      ∑ x : α, p x * q x ≤ ∑ x : α, (3 / 4 : ℝ) * q x :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hp_le x) (hq.1 x))
      _ = 3 / 4 := by rw [← Finset.mul_sum, hq.2, mul_one]

private lemma low_corr_tag_single_step {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hp_max : ∀ x, p x ≤ 1 / 4) (hq_max : ∀ x, q x ≤ 1 / 4)
    {γ : α × α → ℝ} (hγ : IsProbDist γ)
    (hml : ∀ x, ∑ y : α, γ (x, y) = p x)
    (hmr : ∀ y, ∑ x : α, γ (x, y) = q y)
    (hlow : ∀ x y, x ≠ y → (1 / 2 : ℝ) * p x * q y ≤ γ (x, y))
    (f g : α → ℝ) :
    |probCov γ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p f * probVar q g) := by
  classical
  have hml_eq : margLeft γ = p := funext hml
  have hmr_eq : margRight γ = q := funext hmr
  have haux : ∀ (f' g' : α → ℝ), probVar p f' + probVar q g' - 2 * probCov γ f' g' ≥
      (1 / 4 : ℝ) * (probVar p f' + probVar q g') := by
    intro f' g'
    let f0 : α → ℝ := fun x => f' x - probExp p f'
    let g0 : α → ℝ := fun y => g' y - probExp q g'
    have hcov_eq : probCov γ f' g' = ∑ xy : α × α, γ xy * (f0 xy.1 * g0 xy.2) := by
      unfold probCov
      rw [hml_eq, hmr_eq]
    have hvf_eq : probVar p f' = ∑ xy : α × α, γ xy * f0 xy.1 ^ 2 := by
      rw [Fintype.sum_prod_type]
      unfold probVar
      refine Finset.sum_congr rfl (fun x _ => by dsimp only; rw [← Finset.sum_mul, hml x])
    have hvg_eq : probVar q g' = ∑ xy : α × α, γ xy * g0 xy.2 ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold probVar
      refine Finset.sum_congr rfl (fun y _ => by dsimp only; rw [← Finset.sum_mul, hmr y])
    have hsq_exp : ∑ xy : α × α, γ xy * (f0 xy.1 - g0 xy.2) ^ 2 =
        probVar p f' + probVar q g' - 2 * probCov γ f' g' := by
      rw [hvf_eq, hvg_eq, hcov_eq]
      have hpt : ∀ xy : α × α, γ xy * (f0 xy.1 - g0 xy.2) ^ 2 =
          γ xy * f0 xy.1 ^ 2 + γ xy * g0 xy.2 ^ 2 - 2 * (γ xy * (f0 xy.1 * g0 xy.2)) :=
        fun xy => by ring
      rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlow_sum : (1 / 2 : ℝ) * ∑ xy : α × α,
        (if xy.1 ≠ xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) ≤
        ∑ xy : α × α, γ xy * (f0 xy.1 - g0 xy.2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun xy _ => ?_)
      split_ifs with hne
      · have h1 := hlow xy.1 xy.2 hne
        have h2 : (1 / 2 : ℝ) * (p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2) =
            ((1 / 2 : ℝ) * p xy.1 * q xy.2) * (f0 xy.1 - g0 xy.2) ^ 2 := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      · rw [mul_zero]
        exact mul_nonneg (hγ.1 xy) (sq_nonneg _)
    have hind_all : ∑ xy : α × α, p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 =
        probVar p f' + probVar q g' := by
      have hf0_e : ∑ x : α, p x * f0 x = 0 := by
        dsimp [f0]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
        change probExp p f' - probExp p f' = 0; ring
      have hg0_e : ∑ y : α, q y * g0 y = 0 := by
        dsimp [g0]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
        change probExp q g' - probExp q g' = 0; ring
      have hpt : ∀ xy : α × α, p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 =
          (p xy.1 * f0 xy.1 ^ 2) * q xy.2 + p xy.1 * (q xy.2 * g0 xy.2 ^ 2) -
            2 * (p xy.1 * f0 xy.1) * (q xy.2 * g0 xy.2) := fun xy => by ring
      rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      have h1 : ∑ x : α, ∑ y : α, (p x * f0 x ^ 2) * q y = probVar p f' := by
        simp_rw [← Finset.mul_sum, hq.2, mul_one]; rfl
      have h2 : ∑ x : α, ∑ y : α, p x * (q y * g0 y ^ 2) = probVar q g' := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hp.2, one_mul]; rfl
      have h3 : ∑ x : α, ∑ y : α, 2 * (p x * f0 x) * (q y * g0 y) = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hg0_e, mul_zero, Finset.sum_const_zero]
        ring
      rw [h1, h2, h3, sub_zero]
    have hdiag_le : ∑ xy : α × α,
        (if xy.1 = xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) ≤
        (1 / 2 : ℝ) * (probVar p f' + probVar q g') := by
      have hpt : ∀ xy : α × α,
          (if xy.1 = xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) ≤
          if xy.1 = xy.2 then (1 / 2 : ℝ) * (p xy.1 * f0 xy.1 ^ 2 + q xy.2 * g0 xy.2 ^ 2)
            else 0 := by
        intro xy
        by_cases heq : xy.1 = xy.2
        · simp only [heq, ↓reduceIte]
          have hsq : (f0 xy.2 - g0 xy.2) ^ 2 ≤ 2 * f0 xy.2 ^ 2 + 2 * g0 xy.2 ^ 2 := by
            nlinarith [sq_nonneg (f0 xy.2 + g0 xy.2)]
          have hmul : p xy.2 * q xy.2 * (f0 xy.2 - g0 xy.2) ^ 2 ≤
              p xy.2 * q xy.2 * (2 * f0 xy.2 ^ 2 + 2 * g0 xy.2 ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (hp.1 _) (hq.1 _))
          have hq14 : q xy.2 * (2 * f0 xy.2 ^ 2) ≤ (1 / 2 : ℝ) * f0 xy.2 ^ 2 := by
            nlinarith [hq_max xy.2, sq_nonneg (f0 xy.2)]
          have hp14 : p xy.2 * (2 * g0 xy.2 ^ 2) ≤ (1 / 2 : ℝ) * g0 xy.2 ^ 2 := by
            nlinarith [hp_max xy.2, sq_nonneg (g0 xy.2)]
          have hm1 := mul_le_mul_of_nonneg_left hq14 (hp.1 xy.2)
          have hm2 := mul_le_mul_of_nonneg_left hp14 (hq.1 xy.2)
          linarith
        · simp [heq]
      refine le_trans (Finset.sum_le_sum (fun xy _ => hpt xy)) ?_
      rw [Fintype.sum_prod_type]
      have hcoll : ∑ x : α, ∑ y : α,
          (if x = y then (1 / 2 : ℝ) * (p x * f0 x ^ 2 + q y * g0 y ^ 2) else 0) =
          (1 / 2 : ℝ) * (probVar p f' + probVar q g') := by
        have hin : ∀ x : α, ∑ y : α,
            (if x = y then (1 / 2 : ℝ) * (p x * f0 x ^ 2 + q y * g0 y ^ 2) else 0) =
            (1 / 2 : ℝ) * (p x * f0 x ^ 2 + q x * g0 x ^ 2) := fun x => by
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun x _ => hin x), ← Finset.mul_sum, Finset.sum_add_distrib]
        rfl
      rw [hcoll]
    have hsplit_all : ∑ xy : α × α, p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 =
        (∑ xy : α × α, if xy.1 ≠ xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) +
        ∑ xy : α × α, if xy.1 = xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
    linarith
  have hcov_pos : ∀ f' g' : α → ℝ, 2 * probCov γ f' g' ≤
      (3 / 4 : ℝ) * (probVar p f' + probVar q g') := fun f' g' => by
    linarith [haux f' g']
  have hvf_nn : 0 ≤ probVar p f := probVar_nonneg hp.1 f
  have hvg_nn : 0 ≤ probVar q g := probVar_nonneg hq.1 g
  by_cases hzero : probVar p f = 0 ∨ probVar q g = 0
  · have hcs := abs_probCov_le_sqrt hγ f g
    rw [hml_eq, hmr_eq] at hcs
    rcases hzero with hf0 | hg0
    · rw [hf0, zero_mul, Real.sqrt_zero] at hcs ⊢; linarith
    · rw [hg0, mul_zero, Real.sqrt_zero] at hcs ⊢; linarith
  · push Not at hzero
    have hvf_pos : 0 < probVar p f := lt_of_le_of_ne hvf_nn (Ne.symm hzero.1)
    have hvg_pos : 0 < probVar q g := lt_of_le_of_ne hvg_nn (Ne.symm hzero.2)
    let a : ℝ := Real.sqrt (probVar p f)
    let b : ℝ := Real.sqrt (probVar q g)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hvf_pos
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hvg_pos
    have hva : probVar p (fun x => (1 / a) * f x) = 1 := by
      rw [probVar_smul, one_div, inv_pow, Real.sq_sqrt hvf_nn, inv_mul_cancel₀ hvf_pos.ne']
    have hvb : probVar q (fun y => (1 / b) * g y) = 1 := by
      rw [probVar_smul, one_div, inv_pow, Real.sq_sqrt hvg_nn, inv_mul_cancel₀ hvg_pos.ne']
    have hvb_neg : probVar q (fun y => (-1 / b) * g y) = 1 := by
      rw [probVar_smul]
      have hsq : (-1 / b) ^ 2 = (1 / b) ^ 2 := by ring
      rw [hsq, one_div, inv_pow, Real.sq_sqrt hvg_nn, inv_mul_cancel₀ hvg_pos.ne']
    have hp1 := hcov_pos (fun x => (1 / a) * f x) (fun y => (1 / b) * g y)
    have hp2 := hcov_pos (fun x => (1 / a) * f x) (fun y => (-1 / b) * g y)
    rw [hva, hvb, probCov_smul_left, probCov_smul_right] at hp1
    rw [hva, hvb_neg, probCov_smul_left, probCov_smul_right] at hp2
    have habs_norm : |probCov γ f g / (a * b)| ≤ 3 / 4 := by
      rw [abs_le]
      have h1 : (1 / a) * ((1 / b) * probCov γ f g) = probCov γ f g / (a * b) := by ring
      have h2 : (1 / a) * ((-1 / b) * probCov γ f g) = -(probCov γ f g / (a * b)) := by ring
      constructor <;> linarith
    have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
    rw [abs_div, abs_of_pos hab_pos, div_le_iff₀ hab_pos] at habs_norm
    have hsqrt_eq : a * b = Real.sqrt (probVar p f * probVar q g) :=
      (Real.sqrt_mul hvf_nn (probVar q g)).symm
    linarith [hsqrt_eq]

noncomputable def antiCenterCoupling {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) (p q : α → ℝ) : α × α → ℝ := fun xy =>
  if xy.1 = c ∧ xy.2 = c then p c + q c - 1
  else if xy.2 = c then p xy.1
  else if xy.1 = c then q xy.2
  else 0

private lemma antiCenterCoupling_prop {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpc : 3 / 4 ≤ p c) (hqc : 3 / 4 ≤ q c) (f g : α → ℝ) :
    let γ := antiCenterCoupling c p q
    IsProbDist γ ∧
    (∀ x, margLeft γ x = p x) ∧
    (∀ y, margRight γ y = q y) ∧
    (∑ xy : α × α, γ xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) = (1 - p c) + (1 - q c)) ∧
    |probCov γ f g| ≤ (1 / 3 : ℝ) * Real.sqrt (probVar p f * probVar q g) := by
  intro γ
  have hml : ∀ x, ∑ y : α, γ (x, y) = p x := by
    intro x
    by_cases hx : x = c
    · rw [hx]
      rw [← Finset.add_sum_erase Finset.univ (fun y => γ (c, y)) (Finset.mem_univ c)]
      have hc : γ (c, c) = p c + q c - 1 := by simp [γ, antiCenterCoupling]
      have hrest : ∑ y ∈ Finset.univ.erase c, γ (c, y) = 1 - q c := by
        have hpt : ∀ y ∈ Finset.univ.erase c, γ (c, y) = q y := fun y hy => by
          have hne : y ≠ c := (Finset.mem_erase.mp hy).1
          simp [γ, antiCenterCoupling, hne]
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ c)
        linarith [hq.2]
      linarith
    · rw [Finset.sum_eq_single c]
      · simp [γ, antiCenterCoupling, hx]
      · intro y _ hy
        simp [γ, antiCenterCoupling, hx, hy]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hmr : ∀ y, ∑ x : α, γ (x, y) = q y := by
    intro y
    by_cases hy : y = c
    · rw [hy]
      rw [← Finset.add_sum_erase Finset.univ (fun x => γ (x, c)) (Finset.mem_univ c)]
      have hc : γ (c, c) = p c + q c - 1 := by simp [γ, antiCenterCoupling]
      have hrest : ∑ x ∈ Finset.univ.erase c, γ (x, c) = 1 - p c := by
        have hpt : ∀ x ∈ Finset.univ.erase c, γ (x, c) = p x := fun x hx => by
          have hne : x ≠ c := (Finset.mem_erase.mp hx).1
          simp [γ, antiCenterCoupling, hne]
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
        linarith [hp.2]
      linarith
    · rw [Finset.sum_eq_single c]
      · simp [γ, antiCenterCoupling, hy]
      · intro x _ hx
        simp [γ, antiCenterCoupling, hx, hy]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hγ : IsProbDist γ := by
    refine ⟨fun xy => ?_, ?_⟩
    · dsimp [γ, antiCenterCoupling]
      split_ifs
      · linarith
      · exact hp.1 _
      · exact hq.1 _
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      simp_rw [hml]
      exact hp.2
  have hdis : ∑ xy : α × α, γ xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) =
      (1 - p c) + (1 - q c) := by
    have hdiag : ∑ xy : α × α, γ xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) = p c + q c - 1 := by
      rw [Fintype.sum_prod_type]
      have hpt : ∀ x : α, (∑ y : α, γ (x, y) * (if x = y then (1 : ℝ) else 0)) =
          if x = c then p c + q c - 1 else 0 := by
        intro x
        rw [Finset.sum_eq_single x]
        · by_cases hx : x = c
          · subst hx; simp [γ, antiCenterCoupling]
          · simp [γ, antiCenterCoupling, hx]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have htot : ∑ xy : α × α, γ xy =
        (∑ xy : α × α, γ xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) +
        ∑ xy : α × α, γ xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
    rw [hγ.2, hdiag] at htot
    linarith
  have hcov_bound : |probCov γ f g| ≤ (1 / 3 : ℝ) * Real.sqrt (probVar p f * probVar q g) := by
    have hml_eq : margLeft γ = p := funext hml
    have hmr_eq : margRight γ = q := funext hmr
    rw [probCov_eq_exp_prod_sub hγ.2 f g (f c) (g c), hml_eq, hmr_eq]
    have hprod0 : ∑ xy : α × α, γ xy * ((f xy.1 - f c) * (g xy.2 - g c)) = 0 := by
      refine Finset.sum_eq_zero (fun xy _ => ?_)
      by_cases h1 : xy.1 = c
      · simp [h1]
      · by_cases h2 : xy.2 = c
        · simp [h2]
        · simp [γ, antiCenterCoupling, h1, h2]
    rw [hprod0, zero_sub, abs_neg, abs_mul]
    set A : ℝ := probExp p (fun x => f x - f c)
    set B : ℝ := probExp q (fun y => g y - g c)
    let α1 : ℝ := 1 - p c
    let β1 : ℝ := 1 - q c
    have hα_bnd : 0 ≤ α1 ∧ α1 ≤ 1 / 4 := ⟨sub_nonneg.mpr (isProbDist_le_one hp c), by linarith⟩
    have hβ_bnd : 0 ≤ β1 ∧ β1 ≤ 1 / 4 := ⟨sub_nonneg.mpr (isProbDist_le_one hq c), by linarith⟩
    have hA_sq : 3 * A ^ 2 ≤ probVar p f := by
      have hcs := finset_cauchy_schwarz (Finset.univ.erase c)
        (fun x => Real.sqrt (p x)) (fun x => Real.sqrt (p x) * (f x - f c))
      have hA_eq : A =
          ∑ x ∈ Finset.univ.erase c, Real.sqrt (p x) * (Real.sqrt (p x) * (f x - f c)) := by
        dsimp [A]; unfold probExp
        rw [← Finset.add_sum_erase Finset.univ (fun x => p x * (f x - f c)) (Finset.mem_univ c)]
        simp only [sub_self, mul_zero, zero_add]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hp.1 x)]
      have hp_rest : ∑ x ∈ Finset.univ.erase c, Real.sqrt (p x) ^ 2 = α1 := by
        have hpt : ∀ x ∈ Finset.univ.erase c, Real.sqrt (p x) ^ 2 = p x := fun x _ =>
          Real.sq_sqrt (hp.1 x)
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
        linarith [hp.2]
      have hf_rest : ∑ x ∈ Finset.univ.erase c, (Real.sqrt (p x) * (f x - f c)) ^ 2 =
          ∑ x : α, p x * (f x - f c) ^ 2 := by
        have hpt : ∀ x ∈ Finset.univ.erase c, (Real.sqrt (p x) * (f x - f c)) ^ 2 =
            p x * (f x - f c) ^ 2 := fun x _ => by rw [mul_pow, Real.sq_sqrt (hp.1 x)]
        rw [Finset.sum_congr rfl hpt]
        rw [← Finset.add_sum_erase Finset.univ (fun x => p x * (f x - f c) ^ 2) (Finset.mem_univ c)]
        simp
      rw [← hA_eq, hp_rest, hf_rest] at hcs
      have hvar_eq := probVar_eq_exp_sq_sub_sq hp.2 f (f c)
      change probVar p f = ∑ x : α, p x * (f x - f c) ^ 2 - A ^ 2 at hvar_eq
      have hS_nn : 0 ≤ ∑ x : α, p x * (f x - f c) ^ 2 :=
        Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _))
      nlinarith [hS_nn]
    have hB_sq : 3 * B ^ 2 ≤ probVar q g := by
      have hcs := finset_cauchy_schwarz (Finset.univ.erase c)
        (fun y => Real.sqrt (q y)) (fun y => Real.sqrt (q y) * (g y - g c))
      have hB_eq : B =
          ∑ y ∈ Finset.univ.erase c, Real.sqrt (q y) * (Real.sqrt (q y) * (g y - g c)) := by
        dsimp [B]; unfold probExp
        rw [← Finset.add_sum_erase Finset.univ (fun y => q y * (g y - g c)) (Finset.mem_univ c)]
        simp only [sub_self, mul_zero, zero_add]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hq.1 y)]
      have hq_rest : ∑ y ∈ Finset.univ.erase c, Real.sqrt (q y) ^ 2 = β1 := by
        have hpt : ∀ y ∈ Finset.univ.erase c, Real.sqrt (q y) ^ 2 = q y := fun y _ =>
          Real.sq_sqrt (hq.1 y)
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ c)
        linarith [hq.2]
      have hg_rest : ∑ y ∈ Finset.univ.erase c, (Real.sqrt (q y) * (g y - g c)) ^ 2 =
          ∑ y : α, q y * (g y - g c) ^ 2 := by
        have hpt : ∀ y ∈ Finset.univ.erase c, (Real.sqrt (q y) * (g y - g c)) ^ 2 =
            q y * (g y - g c) ^ 2 := fun y _ => by rw [mul_pow, Real.sq_sqrt (hq.1 y)]
        rw [Finset.sum_congr rfl hpt]
        rw [← Finset.add_sum_erase Finset.univ (fun y => q y * (g y - g c) ^ 2) (Finset.mem_univ c)]
        simp
      rw [← hB_eq, hq_rest, hg_rest] at hcs
      have hvar_eq := probVar_eq_exp_sq_sub_sq hq.2 g (g c)
      change probVar q g = ∑ y : α, q y * (g y - g c) ^ 2 - B ^ 2 at hvar_eq
      have hS_nn : 0 ≤ ∑ y : α, q y * (g y - g c) ^ 2 :=
        Finset.sum_nonneg (fun y _ => mul_nonneg (hq.1 y) (sq_nonneg _))
      nlinarith [hS_nn]
    have hmul_sq : (|A| * |B|) ^ 2 ≤ (1 / 9 : ℝ) * (probVar p f * probVar q g) := by
      calc
        (|A| * |B|) ^ 2 = A ^ 2 * B ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
        _ ≤ ((1 / 3 : ℝ) * probVar p f) * ((1 / 3 : ℝ) * probVar q g) :=
          mul_le_mul (by linarith) (by linarith) (sq_nonneg B) (by
            have := probVar_nonneg hp.1 f; positivity)
        _ = (1 / 9 : ℝ) * (probVar p f * probVar q g) := by ring
    have hrw := Real.sqrt_le_sqrt hmul_sq
    rw [Real.sqrt_sq (mul_nonneg (abs_nonneg A) (abs_nonneg B)),
      Real.sqrt_mul (by norm_num),
      show Real.sqrt (1 / 9 : ℝ) = 1 / 3 from by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]] at hrw
    exact hrw
  exact ⟨hγ, fun x => hml x, fun y => hmr y, hdis, hcov_bound⟩

def IsStepBoundedCorrCoupling :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)], ℝ →
      ((∀ i, α i) × (∀ i, α i) → ℝ) → Prop
  | 0, _, _, _, γ => IsProbDist γ
  | n + 1, α, _, ρ, γ =>
      let e := Fin.snocEquiv α
      let γ_init : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) → ℝ :=
        fun xy => ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, xy.1), e (b, xy.2))
      IsProbDist γ ∧
      IsStepBoundedCorrCoupling n (fun i => α i.castSucc) ρ γ_init ∧
      ∃ (p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ)
        (q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ),
        (∀ x, IsProbDist (p_step x)) ∧
        (∀ x', IsProbDist (q_step x')) ∧
        (∀ x a, margLeft γ (e (a, x)) = margLeft γ_init x * p_step x a) ∧
        (∀ x' b, margRight γ (e (b, x')) = margRight γ_init x' * q_step x' b) ∧
        (∀ x x', γ_init (x, x') ≠ 0 →
          let κ : α (Fin.last n) × α (Fin.last n) → ℝ :=
            fun ab => γ (e (ab.1, x), e (ab.2, x')) / γ_init (x, x')
          IsProbDist κ ∧
          (∀ a, margLeft κ a = p_step x a) ∧
          (∀ b, margRight κ b = q_step x' b) ∧
          (∀ f g : α (Fin.last n) → ℝ,
            |probCov κ f g| ≤ ρ * Real.sqrt (probVar (p_step x) f * probVar (q_step x') g)))

private lemma isProbDist_from_coupling_left {α β : Type*} [Fintype α] [Fintype β]
    {γ : α × β → ℝ} (hγ : IsProbDist γ) : IsProbDist (margLeft γ) :=
  margLeft_isProbDist hγ

lemma history_coupling_corr_bound :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] {ρ : ℝ} (hρ : 0 ≤ ρ)
      (γ : (∀ i, α i) × (∀ i, α i) → ℝ)
      (hγ : IsStepBoundedCorrCoupling N α ρ γ) (F G : (∀ i, α i) → ℝ),
      |probCov γ F G| ≤ ρ * Real.sqrt (probVar (margLeft γ) F * probVar (margRight γ) G)
  | 0, α, _, ρ, hρ, γ, hγ, F, G => by
      have hγ_prob : IsProbDist γ := hγ
      have hp_l := margLeft_isProbDist hγ_prob
      have hp_r := margRight_isProbDist hγ_prob
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hcov0 : probCov γ F G = 0 := by
        unfold probCov probExp
        refine Finset.sum_eq_zero (fun xy _ => ?_)
        have hx : xy.1 = x0 := huniq _ _
        have hy : xy.2 = x0 := huniq _ _
        have he1 : ∑ x : ∀ i : Fin 0, α i, margLeft γ x * F x = F x0 := by
          rw [Finset.sum_eq_single x0]
          · have hm1 : margLeft γ x0 = 1 := by
              have h := hp_l.2
              rw [Finset.sum_eq_single x0] at h
              · exact h
              · intro x _ hne; exact (hne (huniq x x0)).elim
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [hm1, one_mul]
          · intro x _ hne; exact (hne (huniq x x0)).elim
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        have he2 : ∑ y : ∀ i : Fin 0, α i, margRight γ y * G y = G x0 := by
          rw [Finset.sum_eq_single x0]
          · have hm1 : margRight γ x0 = 1 := by
              have h := hp_r.2
              rw [Finset.sum_eq_single x0] at h
              · exact h
              · intro y _ hne; exact (hne (huniq y x0)).elim
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [hm1, one_mul]
          · intro y _ hne; exact (hne (huniq y x0)).elim
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [he1, he2, hx, hy, sub_self, zero_mul, mul_zero]
      rw [hcov0, abs_zero]
      exact mul_nonneg hρ (Real.sqrt_nonneg _)
  | n + 1, α, _, ρ, hρ, γ, hγ, F, G => by
      rcases hγ with ⟨hγ_prob, hγ_init, p_step, q_step, hp_s, hq_s, hpf, hqf, hstep⟩
      let e := Fin.snocEquiv α
      let γ_init : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) → ℝ :=
        fun xy => ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, xy.1), e (b, xy.2))
      have hγ_init_prob : IsProbDist γ_init := by
        refine ⟨fun xy => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hγ_prob.1 _)),
          ?_⟩
        dsimp [γ_init]
        rw [Fintype.sum_prod_type]
        let he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
            (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
            ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
        calc
          ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x'))
              = ∑ p1 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc),
                  ∑ p2 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc), γ (e p1, e p2) := by
                rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
                rw [← Fintype.sum_prod_type (f := fun p1 :
                    α (Fin.last n) × (∀ i : Fin n, α i.castSucc) =>
                  ∑ x' : ∀ i : Fin n, α i.castSucc,
                    ∑ b : α (Fin.last n), γ (e p1, e (b, x')))]
                refine Finset.sum_congr rfl (fun p1 _ => ?_)
                rw [Finset.sum_comm]
                exact (Fintype.sum_prod_type (fun p2 => γ (e p1, e p2))).symm
          _ = ∑ z : (∀ i, α i) × (∀ i, α i), γ z := by
                rw [← Fintype.sum_prod_type (f := fun p => γ (e p.1, e p.2))]
                exact Fintype.sum_equiv he_prod _ _ (fun p => by dsimp [he_prod]; rfl)
          _ = 1 := hγ_prob.2
      let p_init := margLeft γ_init
      let q_init := margRight γ_init
      have hp_init : IsProbDist p_init := margLeft_isProbDist hγ_init_prob
      have hq_init : IsProbDist q_init := margRight_isProbDist hγ_init_prob
      let F_bar : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p_step x a * F (e (a, x))
      let G_bar : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q_step x' b * G (e (b, x'))
      have hEF : probExp (margLeft γ) F = probExp p_init F_bar := by
        unfold probExp
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hpt : ∀ a : α (Fin.last n), margLeft γ (e (a, x)) * F (e (a, x)) =
            p_init x * (p_step x a * F (e (a, x))) := fun a => by rw [hpf x a]; ring
        rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.mul_sum]
      have hEG : probExp (margRight γ) G = probExp q_init G_bar := by
        unfold probExp
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        have hpt : ∀ b : α (Fin.last n), margRight γ (e (b, x')) * G (e (b, x')) =
            q_init x' * (q_step x' b * G (e (b, x'))) := fun b => by rw [hqf x' b]; ring
        rw [Finset.sum_congr rfl (fun b _ => hpt b), ← Finset.mul_sum]
      have hVarF : probVar (margLeft γ) F = probVar p_init F_bar +
          ∑ x : ∀ i : Fin n, α i.castSucc,
            p_init x * probVar (p_step x) (fun a => F (e (a, x))) := by
        unfold probVar
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, hEF]
        have hpt : ∀ x : ∀ i : Fin n, α i.castSucc,
            (∑ a : α (Fin.last n),
              margLeft γ (e (a, x)) * (F (e (a, x)) - probExp p_init F_bar) ^ 2) =
            p_init x * (F_bar x - probExp p_init F_bar) ^ 2 +
              p_init x * probVar (p_step x) (fun a => F (e (a, x))) := by
          intro x
          have hsum_a : ∑ a : α (Fin.last n),
              margLeft γ (e (a, x)) * (F (e (a, x)) - probExp p_init F_bar) ^ 2 =
              p_init x * ∑ a : α (Fin.last n), p_step x a *
                ((F (e (a, x)) - F_bar x) + (F_bar x - probExp p_init F_bar)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => by rw [hpf x a]; ring)
          have h0 : ∑ a : α (Fin.last n), p_step x a * (F (e (a, x)) - F_bar x) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp_s x).2, one_mul]
            change F_bar x - F_bar x = 0; ring
          have hexp : ∑ a : α (Fin.last n), p_step x a *
              ((F (e (a, x)) - F_bar x) + (F_bar x - probExp p_init F_bar)) ^ 2 =
              probVar (p_step x) (fun a => F (e (a, x))) +
                (F_bar x - probExp p_init F_bar) ^ 2 := by
            have hpt2 : ∀ a : α (Fin.last n),
                p_step x a * ((F (e (a, x)) - F_bar x) + (F_bar x - probExp p_init F_bar)) ^ 2 =
                p_step x a * (F (e (a, x)) - F_bar x) ^ 2 +
                  (2 * (F_bar x - probExp p_init F_bar)) * (p_step x a * (F (e (a, x)) - F_bar x)) +
                  p_step x a * (F_bar x - probExp p_init F_bar) ^ 2 := fun a => by ring
            rw [Finset.sum_congr rfl (fun a _ => hpt2 a), Finset.sum_add_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero, ← Finset.sum_mul,
              (hp_s x).2, one_mul]
            rfl
          rw [hsum_a, hexp]
          ring
        rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib]
        rfl
      have hVarG : probVar (margRight γ) G = probVar q_init G_bar +
          ∑ x' : ∀ i : Fin n, α i.castSucc,
            q_init x' * probVar (q_step x') (fun b => G (e (b, x'))) := by
        unfold probVar
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, hEG]
        have hpt : ∀ x' : ∀ i : Fin n, α i.castSucc,
            (∑ b : α (Fin.last n), margRight γ (e (b, x')) *
              (G (e (b, x')) - probExp q_init G_bar) ^ 2) =
            q_init x' * (G_bar x' - probExp q_init G_bar) ^ 2 +
              q_init x' * probVar (q_step x') (fun b => G (e (b, x'))) := by
          intro x'
          have hsum_b : ∑ b : α (Fin.last n),
              margRight γ (e (b, x')) * (G (e (b, x')) - probExp q_init G_bar) ^ 2 =
              q_init x' * ∑ b : α (Fin.last n), q_step x' b *
                ((G (e (b, x')) - G_bar x') + (G_bar x' - probExp q_init G_bar)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => by rw [hqf x' b]; ring)
          have h0 : ∑ b : α (Fin.last n), q_step x' b * (G (e (b, x')) - G_bar x') = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hq_s x').2, one_mul]
            change G_bar x' - G_bar x' = 0; ring
          have hexp : ∑ b : α (Fin.last n), q_step x' b *
              ((G (e (b, x')) - G_bar x') + (G_bar x' - probExp q_init G_bar)) ^ 2 =
              probVar (q_step x') (fun b => G (e (b, x'))) +
                (G_bar x' - probExp q_init G_bar) ^ 2 := by
            have hpt2 : ∀ b : α (Fin.last n),
                q_step x' b * ((G (e (b, x')) - G_bar x') + (G_bar x' - probExp q_init G_bar)) ^ 2 =
                q_step x' b * (G (e (b, x')) - G_bar x') ^ 2 +
                  (2 * (G_bar x' - probExp q_init G_bar)) *
                    (q_step x' b * (G (e (b, x')) - G_bar x')) +
                  q_step x' b * (G_bar x' - probExp q_init G_bar) ^ 2 := fun b => by ring
            rw [Finset.sum_congr rfl (fun b _ => hpt2 b), Finset.sum_add_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero, ← Finset.sum_mul,
              (hq_s x').2, one_mul]
            rfl
          rw [hsum_b, hexp]
          ring
        rw [Finset.sum_congr rfl (fun x' _ => hpt x'), Finset.sum_add_distrib]
        rfl
      have hCov_split : probCov γ F G = probCov γ_init F_bar G_bar +
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            if γ_init xy = 0 then 0 else γ_init xy *
              probCov (fun ab => γ (e (ab.1, xy.1), e (ab.2, xy.2)) / γ_init xy)
                (fun a => F (e (a, xy.1))) (fun b => G (e (b, xy.2))) := by
        unfold probCov
        rw [hEF, hEG]
        let he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
            (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
            ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
        rw [← Equiv.sum_comp he_prod, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        have hprod_eq : ∀ a x b x', he_prod ((a, x), (b, x')) = (e (a, x), e (b, x')) :=
          fun _ _ _ _ => by dsimp [he_prod]; rfl
        simp_rw [hprod_eq]
        rw [Fintype.sum_prod_type]
        have hml_eq : margLeft γ_init = p_init := rfl
        have hmr_eq : margRight γ_init = q_init := rfl
        rw [hml_eq, hmr_eq]
        have hreord : (∑ a : α (Fin.last n), ∑ x : ∀ i : Fin n, α i.castSucc,
            ∑ b : α (Fin.last n), ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ (e (a, x), e (b, x')) * ((F (e (a, x)) - probExp p_init F_bar) *
                (G (e (b, x')) - probExp q_init G_bar))) =
            ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n),
                γ (e (a, x), e (b, x')) * ((F (e (a, x)) - probExp p_init F_bar) *
                  (G (e (b, x')) - probExp q_init G_bar)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
        rw [hreord, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        by_cases h0 : γ_init (x, x') = 0
        · have hγ0 : ∀ a b, γ (e (a, x), e (b, x')) = 0 := fun a b => by
            have hle1 : ∑ b' : α (Fin.last n), γ (e (a, x), e (b', x')) ≤ γ_init (x, x') :=
              Finset.single_le_sum (fun a' _ => Finset.sum_nonneg (fun _ _ => hγ_prob.1 _))
                (Finset.mem_univ a)
            have hle2 : γ (e (a, x), e (b, x')) ≤
                ∑ b' : α (Fin.last n), γ (e (a, x), e (b', x')) :=
              Finset.single_le_sum (fun _ _ => hγ_prob.1 _) (Finset.mem_univ b)
            linarith [hγ_prob.1 (e (a, x), e (b, x'))]
          simp [h0, hγ0]
        · simp only [h0, ↓reduceIte]
          obtain ⟨hκ_prob, hκl, hκr, _⟩ := hstep x x' h0
          let κ : α (Fin.last n) × α (Fin.last n) → ℝ :=
            fun ab => γ (e (ab.1, x), e (ab.2, x')) / γ_init (x, x')
          have hml_κ : margLeft κ = p_step x := funext hκl
          have hmr_κ : margRight κ = q_step x' := funext hκr
          have hcov_κ : γ_init (x, x') * probCov κ
              (fun a => F (e (a, x))) (fun b => G (e (b, x'))) =
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G (e (b, x')) - G_bar x')) := by
            unfold probCov
            rw [hml_κ, hmr_κ, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            dsimp [κ, F_bar, G_bar]
            field_simp [h0]
          have hcross1 : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar)) = 0 := by
            have hpt : ∀ a : α (Fin.last n), (∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar))) =
                γ_init (x, x') * (p_step x a * (F (e (a, x)) - F_bar x)) *
                  (G_bar x' - probExp q_init G_bar) := fun a => by
              have hsum_b : ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) =
                  γ_init (x, x') * p_step x a := by
                have := hκl a
                unfold margLeft at this
                rw [← finset_sum_div, div_eq_iff h0, mul_comm] at this
                exact this
              calc
                ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                    ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar)) =
                    (∑ b : α (Fin.last n), γ (e (a, x), e (b, x'))) *
                      ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar)) := by
                  rw [Finset.sum_mul]
                _ = γ_init (x, x') * (p_step x a * (F (e (a, x)) - F_bar x)) *
                      (G_bar x' - probExp q_init G_bar) := by rw [hsum_b]; ring
            rw [Finset.sum_congr rfl (fun a _ => hpt a)]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            have h0_a : ∑ a : α (Fin.last n), p_step x a * (F (e (a, x)) - F_bar x) = 0 := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp_s x).2, one_mul]
              change F_bar x - F_bar x = 0; ring
            rw [h0_a, zero_mul, mul_zero]
          have hcross2 : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x')) = 0 := by
            rw [Finset.sum_comm]
            have hpt : ∀ b : α (Fin.last n), (∑ a : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x'))) =
                γ_init (x, x') * (F_bar x - probExp p_init F_bar) *
                  (q_step x' b * (G (e (b, x')) - G_bar x')) := fun b => by
              have hsum_a : ∑ a : α (Fin.last n), γ (e (a, x), e (b, x')) =
                  γ_init (x, x') * q_step x' b := by
                have := hκr b
                unfold margRight at this
                rw [← finset_sum_div, div_eq_iff h0, mul_comm] at this
                exact this
              calc
                ∑ a : α (Fin.last n), γ (e (a, x), e (b, x')) *
                    ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x')) =
                    (∑ a : α (Fin.last n), γ (e (a, x), e (b, x'))) *
                      ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x')) := by
                  rw [Finset.sum_mul]
                _ = γ_init (x, x') * (F_bar x - probExp p_init F_bar) *
                      (q_step x' b * (G (e (b, x')) - G_bar x')) := by rw [hsum_a]; ring
            rw [Finset.sum_congr rfl (fun b _ => hpt b), ← Finset.mul_sum]
            have h0_b : ∑ b : α (Fin.last n), q_step x' b * (G (e (b, x')) - G_bar x') = 0 := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hq_s x').2, one_mul]
              change G_bar x' - G_bar x' = 0; ring
            rw [h0_b, mul_zero]
          have hconst_ab : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F_bar x - probExp p_init F_bar) * (G_bar x' - probExp q_init G_bar)) =
              γ_init (x, x') * ((F_bar x - probExp p_init F_bar) *
                (G_bar x' - probExp q_init G_bar)) := by
            simp_rw [← Finset.sum_mul]; rfl
          have hdecomp : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F (e (a, x)) - probExp p_init F_bar) *
                (G (e (b, x')) - probExp q_init G_bar)) =
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F_bar x - probExp p_init F_bar) * (G_bar x' - probExp q_init G_bar))) +
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar))) +
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x'))) +
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G (e (b, x')) - G_bar x'))) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
          rw [hdecomp, hconst_ab, hcross1, hcross2, add_zero, add_zero, hcov_κ]
      have hih := history_coupling_corr_bound n (fun i => α i.castSucc) hρ γ_init
        hγ_init F_bar G_bar
      let A1 : ℝ := probVar p_init F_bar
      let B1 : ℝ := probVar q_init G_bar
      let A2 : ℝ := ∑ x : ∀ i : Fin n, α i.castSucc,
        p_init x * probVar (p_step x) (fun a => F (e (a, x)))
      let B2 : ℝ := ∑ x' : ∀ i : Fin n, α i.castSucc,
        q_init x' * probVar (q_step x') (fun b => G (e (b, x')))
      have hA1_nn : 0 ≤ A1 := probVar_nonneg hp_init.1 F_bar
      have hB1_nn : 0 ≤ B1 := probVar_nonneg hq_init.1 G_bar
      have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg (fun x _ =>
        mul_nonneg (hp_init.1 x) (probVar_nonneg (hp_s x).1 _))
      have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg (fun x' _ =>
        mul_nonneg (hq_init.1 x') (probVar_nonneg (hq_s x').1 _))
      have hstep_abs : |∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          if γ_init xy = 0 then 0 else γ_init xy *
            probCov (fun ab => γ (e (ab.1, xy.1), e (ab.2, xy.2)) / γ_init xy)
              (fun a => F (e (a, xy.1))) (fun b => G (e (b, xy.2)))| ≤
          ρ * Real.sqrt (A2 * B2) := by
        have h1 : |∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            if γ_init xy = 0 then 0 else γ_init xy *
              probCov (fun ab => γ (e (ab.1, xy.1), e (ab.2, xy.2)) / γ_init xy)
                (fun a => F (e (a, xy.1))) (fun b => G (e (b, xy.2)))| ≤
            ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              ρ * (Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
                Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2))))) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun xy _ => ?_))
          by_cases h0 : γ_init xy = 0
          · simp only [h0, ↓reduceIte, abs_zero, zero_mul, Real.sqrt_zero]
            positivity
          · simp only [h0, ↓reduceIte, abs_mul, abs_of_nonneg (hγ_init_prob.1 xy)]
            have hb := (hstep xy.1 xy.2 h0).2.2.2 (fun a => F (e (a, xy.1)))
              (fun b => G (e (b, xy.2)))
            have hmul := mul_le_mul_of_nonneg_left hb (hγ_init_prob.1 xy)
            have hrw : γ_init xy * (ρ * Real.sqrt (probVar (p_step xy.1)
                (fun a => F (e (a, xy.1))) * probVar (q_step xy.2)
                (fun b => G (e (b, xy.2))))) =
                ρ * (Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
                  Real.sqrt (γ_init xy * probVar (q_step xy.2)
                    (fun b => G (e (b, xy.2))))) := by
              rw [Real.sqrt_mul (hγ_init_prob.1 xy), Real.sqrt_mul (hγ_init_prob.1 xy),
                Real.sqrt_mul (probVar_nonneg (hp_s xy.1).1 _)]
              have heq_sq : Real.sqrt (γ_init xy) * Real.sqrt (γ_init xy) = γ_init xy :=
                Real.mul_self_sqrt (hγ_init_prob.1 xy)
              calc
                γ_init xy * (ρ * (Real.sqrt (probVar (p_step xy.1) _) *
                    Real.sqrt (probVar (q_step xy.2) _)))
                    = ρ * ((Real.sqrt (γ_init xy) * Real.sqrt (γ_init xy)) *
                        (Real.sqrt (probVar (p_step xy.1) _) *
                          Real.sqrt (probVar (q_step xy.2) _))) := by rw [heq_sq]; ring
                _ = ρ * (Real.sqrt (γ_init xy) * Real.sqrt (probVar (p_step xy.1) _) *
                      (Real.sqrt (γ_init xy) * Real.sqrt (probVar (q_step xy.2) _))) := by ring
            linarith
        have hcs := finset_cauchy_schwarz
          (Finset.univ : Finset ((∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc)))
          (fun xy => Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))))
          (fun xy => Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))))
        have hsq1 : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) ^ 2 = A2 := by
          have hpt : ∀ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) ^ 2 =
              γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1))) := fun xy =>
            Real.sq_sqrt (mul_nonneg (hγ_init_prob.1 xy) (probVar_nonneg (hp_s xy.1).1 _))
          rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => by dsimp only; rw [← Finset.sum_mul]; rfl)
        have hsq2 : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) ^ 2 = B2 := by
          have hpt : ∀ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) ^ 2 =
              γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2))) := fun xy =>
            Real.sq_sqrt (mul_nonneg (hγ_init_prob.1 xy) (probVar_nonneg (hq_s xy.2).1 _))
          rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => by dsimp only; rw [← Finset.sum_mul]; rfl)
        rw [hsq1, hsq2] at hcs
        have hsqrt_cs : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
              Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) ≤
            Real.sqrt (A2 * B2) := by
          have hnn : 0 ≤ ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
                Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) :=
            Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt hcs
        rw [← Finset.mul_sum] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hsqrt_cs hρ)
      have htri : |probCov γ F G| ≤ ρ * (Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2)) := by
        rw [hCov_split]
        exact le_trans (abs_add_le _ _) (by linarith [hih, hstep_abs])
      have hpair : Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2) ≤
          Real.sqrt ((A1 + A2) * (B1 + B2)) := by
        have hnn : 0 ≤ Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hnn]
        refine Real.sqrt_le_sqrt ?_
        have hsq_sum : (Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2)) ^ 2 =
            A1 * B1 + A2 * B2 + 2 * (Real.sqrt (A1 * B2) * Real.sqrt (A2 * B1)) := by
          rw [add_sq, Real.sq_sqrt (mul_nonneg hA1_nn hB1_nn),
            Real.sq_sqrt (mul_nonneg hA2_nn hB2_nn)]
          have hm1 : Real.sqrt (A1 * B1) * Real.sqrt (A2 * B2) =
              Real.sqrt (A1 * B2) * Real.sqrt (A2 * B1) := by
            rw [Real.sqrt_mul hA1_nn, Real.sqrt_mul hA2_nn, Real.sqrt_mul hA1_nn,
              Real.sqrt_mul hA2_nn]
            ring
          linarith
        have h2le : 2 * (Real.sqrt (A1 * B2) * Real.sqrt (A2 * B1)) ≤ A1 * B2 + A2 * B1 := by
          nlinarith [sq_nonneg (Real.sqrt (A1 * B2) - Real.sqrt (A2 * B1)),
            Real.sq_sqrt (mul_nonneg hA1_nn hB2_nn), Real.sq_sqrt (mul_nonneg hA2_nn hB1_nn)]
        linarith
      rw [hVarF, hVarG]
      exact le_trans htri (mul_le_mul_of_nonneg_left hpair hρ)

private lemma low_corr_history_mode_bound {Ω : Type*} [Fintype Ω]
    {γ : Ω × Ω → ℝ} (hγ : IsProbDist γ) {p : Ω → ℝ}
    (hml : margLeft γ = p) (hmr : margRight γ = p)
    (θ : Ω → ℝ) (hθ01 : ∀ x, θ x = 0 ∨ θ x = 1)
    (hcorr : |probCov γ θ θ| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p θ * probVar p θ)) :
    let eθ := probExp p θ
    let S : ℝ := if 1 / 2 ≤ eθ then 1 else 0
    let m : ℝ := min eθ (1 - eθ)
    probExp p (fun x => |θ x - S|) = m ∧
    m / 4 ≤ ∑ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| := by
  intro eθ S m
  have hp : IsProbDist p := hml ▸ margLeft_isProbDist hγ
  have heθ_bnd : 0 ≤ eθ ∧ eθ ≤ 1 := by
    have h0 : ∀ x, 0 ≤ p x * θ x := fun x =>
      mul_nonneg (hp.1 x) (by rcases hθ01 x with h | h <;> linarith)
    have h1 : ∀ x, p x * θ x ≤ p x := fun x =>
      mul_le_of_le_one_right (hp.1 x) (by rcases hθ01 x with h | h <;> linarith)
    exact ⟨Finset.sum_nonneg (fun x _ => h0 x),
      le_trans (Finset.sum_le_sum (fun x _ => h1 x)) hp.2.le⟩
  have hm_eq : probExp p (fun x => |θ x - S|) = m := by
    by_cases hS : 1 / 2 ≤ eθ
    · have hS1 : S = 1 := by dsimp [S]; simp only [hS, ↓reduceIte]
      have hm1 : m = 1 - eθ := min_eq_right (by linarith)
      rw [hS1, hm1]
      unfold probExp
      have hpt : ∀ x : Ω, p x * |θ x - 1| = p x - p x * θ x := fun x => by
        rcases hθ01 x with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, hp.2]
      rfl
    · have hS0 : S = 0 := by dsimp [S]; simp only [hS, ↓reduceIte]
      have hm0 : m = eθ := min_eq_left (by linarith)
      rw [hS0, hm0]
      unfold probExp
      have hpt : ∀ x : Ω, p x * |θ x - 0| = p x * θ x := fun x => by
        rcases hθ01 x with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [Finset.sum_congr rfl (fun x _ => hpt x)]
      rfl
  have hvar_eq : probVar p θ = eθ * (1 - eθ) := by
    have hsq : ∀ x : Ω, θ x ^ 2 = θ x := fun x => by
      rcases hθ01 x with h | h <;> simp [h]
    have hvar := probVar_eq_exp_sq_sub_sq hp.2 θ 0
    have he0 : probExp p (fun x => θ x - 0) = eθ := by
      dsimp [eθ]; unfold probExp; simp
    have hsq_sum : ∑ x : Ω, p x * (θ x - 0) ^ 2 = eθ := by
      simp_rw [sub_zero, hsq]; rfl
    rw [hvar, he0, hsq_sum]
    ring
  have hsqrt_var : Real.sqrt (probVar p θ * probVar p θ) = probVar p θ :=
    Real.sqrt_mul_self (probVar_nonneg hp.1 θ)
  rw [hsqrt_var] at hcorr
  have hdiff_sq : ∑ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| =
      2 * probVar p θ - 2 * probCov γ θ θ := by
    have hpt1 : ∀ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| =
        γ xy * (θ xy.1 - θ xy.2) ^ 2 := fun xy => by
      rcases hθ01 xy.1 with h1 | h1 <;> rcases hθ01 xy.2 with h2 | h2 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun xy _ => hpt1 xy)]
    have hcov_eq := probCov_eq_exp_prod_sub hγ.2 θ θ eθ eθ
    have hvf_eq : probVar p θ = ∑ xy : Ω × Ω, γ xy * (θ xy.1 - eθ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      unfold probVar
      refine Finset.sum_congr rfl (fun x _ => by
        have hmx : ∑ y : Ω, γ (x, y) = p x := by rw [← hml]; rfl
        dsimp only; rw [← Finset.sum_mul, hmx])
    have hvg_eq : probVar p θ = ∑ xy : Ω × Ω, γ xy * (θ xy.2 - eθ) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold probVar
      refine Finset.sum_congr rfl (fun y _ => by
        have hmy : ∑ x : Ω, γ (x, y) = p y := by rw [← hmr]; rfl
        dsimp only; rw [← Finset.sum_mul, hmy])
    have he1 : probExp (margLeft γ) (fun x => θ x - eθ) = 0 := by
      rw [hml]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      change eθ - eθ = 0; ring
    have he2 : probExp (margRight γ) (fun y => θ y - eθ) = 0 := by
      rw [hmr]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      change eθ - eθ = 0; ring
    rw [he1, zero_mul, sub_zero] at hcov_eq
    have hsq_pt : ∀ xy : Ω × Ω, γ xy * (θ xy.1 - θ xy.2) ^ 2 =
        γ xy * (θ xy.1 - eθ) ^ 2 + γ xy * (θ xy.2 - eθ) ^ 2 -
          2 * (γ xy * ((θ xy.1 - eθ) * (θ xy.2 - eθ))) := fun xy => by ring
    rw [Finset.sum_congr rfl (fun xy _ => hsq_pt xy), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← hvf_eq, ← hvg_eq, ← hcov_eq]
    ring
  have hm_bnd : eθ * (1 - eθ) ≥ m / 2 := by
    by_cases h12 : eθ ≤ 1 - eθ
    · have hm_l : m = eθ := min_eq_left h12
      rw [hm_l]
      nlinarith [heθ_bnd.1]
    · have hm_r : m = 1 - eθ := min_eq_right (le_of_not_ge h12)
      rw [hm_r]
      nlinarith [heθ_bnd.2]
  have hcov_le : probCov γ θ θ ≤ (3 / 4 : ℝ) * probVar p θ := (abs_le.mp hcorr).2
  refine ⟨hm_eq, ?_⟩
  linarith [hvar_eq]

lemma isProbDist_dirac_step {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    IsProbDist (fun a : α => if a = a₀ then (1 : ℝ) else 0) :=
  isProbDist_dirac a₀

noncomputable def buildStepCoupling :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)],
      (∀ i, α i) →
      ((∀ i, α i) → ℝ) → ((∀ i, α i) → ℝ) →
      (∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ)) →
      ((∀ i, α i) × (∀ i, α i) → ℝ)
  | 0, _, _, _, _, _, _, _ => fun _ => 1
  | n + 1, α, _, _, inhab, p, q, stepOp =>
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      fun uv =>
        let ax := e.symm uv.1
        let bx := e.symm uv.2
        γ_init (ax.2, bx.2) * stepOp (Fin.last n) (p_step ax.2) (q_step bx.2) (ax.1, bx.1)

lemma buildStepCoupling_prop :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ), IsProbDist p → IsProbDist q →
      ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ)),
      (∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))) →
      let γ := buildStepCoupling N α inhab p q stepOp
      IsProbDist γ ∧
      margLeft γ = p ∧
      margRight γ = q ∧
      IsStepBoundedCorrCoupling N α ρ γ
  | 0, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, _ => by
      let γ := buildStepCoupling 0 α inhab p q stepOp
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hp1 : p x0 = 1 := by
        have h := hp.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hq1 : q x0 = 1 := by
        have h := hq.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hγ : IsProbDist γ := ⟨fun _ => zero_le_one, by
        rw [Finset.sum_eq_single (x0, x0)]
        · rfl
        · intro xy _ hxy
          exfalso; apply hxy; ext i <;> exact Fin.elim0 i
        · intro hk; exact (hk (Finset.mem_univ _)).elim⟩
      have hml : margLeft γ = p := by
        ext x
        rw [huniq x x0]
        unfold margLeft γ buildStepCoupling
        rw [Finset.sum_eq_single x0]
        · exact hp1.symm
        · intro y _ hy; exact (hy (huniq y x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hmr : margRight γ = q := by
        ext y
        rw [huniq y x0]
        unfold margRight γ buildStepCoupling
        rw [Finset.sum_eq_single x0]
        · exact hq1.symm
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      exact ⟨hγ, hml, hmr, show IsStepBoundedCorrCoupling 0 α ρ γ from hγ⟩
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := by
        refine ⟨fun x => Finset.sum_nonneg (fun a _ => hp.1 _), ?_⟩
        dsimp [p_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2
      have hq_init : IsProbDist q_init := by
        refine ⟨fun x' => Finset.sum_nonneg (fun b _ => hq.1 _), ?_⟩
        dsimp [q_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => ?_, ?_⟩
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg (hp.1 _) (hp_init.1 x)
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => ?_, ?_⟩
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg (hq.1 _) (hq_init.1 x')
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hih := buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc) (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
      rcases hih with ⟨hγ_init_prob, hml_init, hmr_init, hcorr_init⟩
      let γ := buildStepCoupling (n + 1) α inhab p q stepOp
      have hstep_last : ∀ x x',
          let κ := stepOp (Fin.last n) (p_step x) (q_step x')
          IsProbDist κ ∧ margLeft κ = p_step x ∧ margRight κ = q_step x' ∧
          (∀ f g : α (Fin.last n) → ℝ,
            |probCov κ f g| ≤ ρ * Real.sqrt (probVar (p_step x) f * probVar (q_step x') g)) :=
        fun x x' => hstepOp (Fin.last n) (p_step x) (q_step x') (hp_s x) (hq_s x')
      let he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hγ_eval : ∀ a b x x',
          γ (e (a, x), e (b, x')) =
            γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b) := by
        intro a b x x'
        change γ_init ((e.symm (e (a, x))).2, (e.symm (e (b, x'))).2) *
          stepOp (Fin.last n) (p_step (e.symm (e (a, x))).2)
            (q_step (e.symm (e (b, x'))).2)
            ((e.symm (e (a, x))).1, (e.symm (e (b, x'))).1) = _
        simp [e.symm_apply_apply]
      have hγ_init_eq : (fun xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) =>
          ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, xy.1), e (b, xy.2))) = γ_init := by
        ext ⟨x, x'⟩
        simp_rw [hγ_eval, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type, (hstep_last x x').1.2, mul_one]
      have hml : margLeft γ = p := by
        ext u
        obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective u
        unfold margLeft
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp_rw [hγ_eval]
        have hsum_x' : ∀ x' : ∀ i : Fin n, α i.castSucc,
            (∑ b : α (Fin.last n),
              γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b)) =
            γ_init (x, x') * p_step x a := fun x' => by
          rw [← Finset.mul_sum]
          congr 1
          have := (hstep_last x x').2.1
          exact congrFun this a
        rw [Finset.sum_comm]
        simp_rw [hsum_x', ← Finset.sum_mul]
        have hml_x : ∑ x' : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = p_init x := by
          rw [← hml_init]; rfl
        rw [hml_x]
        by_cases hx : p_init x = 0
        · have h0 : p (e (a, x)) = 0 := by
            have hle := Finset.single_le_sum (fun a' _ => hp.1 (e (a', x))) (Finset.mem_univ a)
            change p (e (a, x)) ≤ p_init x at hle
            linarith [hp.1 (e (a, x))]
          rw [hx, zero_mul, h0]
        · dsimp [p_step]; simp only [hx, ↓reduceIte]; field_simp [hx]
      have hmr : margRight γ = q := by
        ext v
        obtain ⟨⟨b, x'⟩, rfl⟩ := e.surjective v
        unfold margRight
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp_rw [hγ_eval]
        have hsum_x : ∀ x : ∀ i : Fin n, α i.castSucc,
            (∑ a : α (Fin.last n),
              γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b)) =
            γ_init (x, x') * q_step x' b := fun x => by
          rw [← Finset.mul_sum]
          congr 1
          have := (hstep_last x x').2.2.1
          exact congrFun this b
        rw [Finset.sum_comm]
        simp_rw [hsum_x, ← Finset.sum_mul]
        have hmr_x' : ∑ x : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = q_init x' := by
          rw [← hmr_init]; rfl
        rw [hmr_x']
        by_cases hx' : q_init x' = 0
        · have h0 : q (e (b, x')) = 0 := by
            have hle := Finset.single_le_sum (fun b' _ => hq.1 (e (b', x'))) (Finset.mem_univ b)
            change q (e (b, x')) ≤ q_init x' at hle
            linarith [hq.1 (e (b, x'))]
          rw [hx', zero_mul, h0]
        · dsimp [q_step]; simp only [hx', ↓reduceIte]; field_simp [hx']
      have hγ_prob : IsProbDist γ := by
        refine ⟨fun uv => mul_nonneg (hγ_init_prob.1 _) ((hstep_last _ _).1.1 _), ?_⟩
        rw [Fintype.sum_prod_type]
        have h1 : ∑ u : ∀ i, α i, ∑ v : ∀ i, α i, γ (u, v) = ∑ u : ∀ i, α i, margLeft γ u := rfl
        rw [h1, hml, hp.2]
      have hcorr : IsStepBoundedCorrCoupling (n + 1) α ρ γ := by
        refine ⟨hγ_prob, ?_, p_step, q_step, hp_s, hq_s, ?_, ?_, ?_⟩
        · change IsStepBoundedCorrCoupling n (fun i => α i.castSucc) ρ
            (fun xy => ∑ a, ∑ b, γ (e (a, xy.1), e (b, xy.2)))
          rw [hγ_init_eq]
          exact hcorr_init
        · intro x a
          have heq_ml : margLeft (fun xy : (∀ i : Fin n, α i.castSucc) ×
              (∀ i : Fin n, α i.castSucc) => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x =
              p_init x := by
            have hfun := hγ_init_eq
            change margLeft (fun xy => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x = p_init x
            rw [hfun, hml_init]
          rw [heq_ml, hml]
          by_cases hx : p_init x = 0
          · have h0 : p (e (a, x)) = 0 := by
              have hle := Finset.single_le_sum (fun a' _ => hp.1 (e (a', x))) (Finset.mem_univ a)
              change p (e (a, x)) ≤ p_init x at hle
              linarith [hp.1 (e (a, x))]
            rw [hx, zero_mul, h0]
          · dsimp [p_step, e]; simp only [hx, ↓reduceIte]; field_simp [hx]
        · intro x' b
          have heq_mr : margRight (fun xy : (∀ i : Fin n, α i.castSucc) ×
              (∀ i : Fin n, α i.castSucc) => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x' =
              q_init x' := by
            have hfun := hγ_init_eq
            change margRight (fun xy => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x' = q_init x'
            rw [hfun, hmr_init]
          rw [heq_mr, hmr]
          by_cases hx' : q_init x' = 0
          · have h0 : q (e (b, x')) = 0 := by
              have hle := Finset.single_le_sum (fun b' _ => hq.1 (e (b', x'))) (Finset.mem_univ b)
              change q (e (b, x')) ≤ q_init x' at hle
              linarith [hq.1 (e (b, x'))]
            rw [hx', zero_mul, h0]
          · dsimp [q_step, e]; simp only [hx', ↓reduceIte]; field_simp [hx']
        · intro x x' hne
          have hgi : (∑ a0 : α (Fin.last n), ∑ b0 : α (Fin.last n),
              γ (e (a0, x), e (b0, x'))) = γ_init (x, x') := congrFun hγ_init_eq (x, x')
          have hne' : γ_init (x, x') ≠ 0 := by rw [← hgi]; exact hne
          have hκ_eq : (fun ab : α (Fin.last n) × α (Fin.last n) =>
              γ (e (ab.1, x), e (ab.2, x')) /
                (∑ a0, ∑ b0, γ (e (a0, x), e (b0, x')))) =
              stepOp (Fin.last n) (p_step x) (q_step x') := by
            ext ab
            rw [hgi, hγ_eval ab.1 ab.2 x x', mul_div_cancel_left₀ _ hne']
          rw [hκ_eq]
          exact ⟨(hstep_last x x').1, fun a => congrFun (hstep_last x x').2.1 a,
            fun b => congrFun (hstep_last x x').2.2.1 b, (hstep_last x x').2.2.2⟩
      exact ⟨hγ_prob, hml, hmr, hcorr⟩

noncomputable def expectedStepSum :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)],
      (∀ i, α i) →
      ((∀ i, α i) → ℝ) → ((∀ i, α i) → ℝ) →
      (∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ)) →
      (∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ) → ℝ) → ℝ
  | 0, _, _, _, _, _, _, _, _ => 0
  | n + 1, α, _, _, inhab, p, q, stepOp, stepCost =>
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      expectedStepSum n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init (fun i => stepOp i.castSucc) (fun i => stepCost i.castSucc) +
      ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
        γ_init xy * stepCost (Fin.last n) (p_step xy.1) (q_step xy.2)
          (stepOp (Fin.last n) (p_step xy.1) (q_step xy.2))

lemma expectedStepSum_add :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ)
      (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (c1 c2 : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ) → ℝ),
      expectedStepSum N α inhab p q stepOp (fun i p0 q0 κ => c1 i p0 q0 κ + c2 i p0 q0 κ) =
        expectedStepSum N α inhab p q stepOp c1 + expectedStepSum N α inhab p q stepOp c2
  | 0, _, _, _, _, _, _, _, _, _ => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, stepOp, c1, c2 => by
      dsimp only [expectedStepSum]
      rw [expectedStepSum_add n (fun i => α i.castSucc)]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring

lemma expectedStepSum_sub :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ)
      (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (c1 c2 : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ) → ℝ),
      expectedStepSum N α inhab p q stepOp (fun i p0 q0 κ => c1 i p0 q0 κ - c2 i p0 q0 κ) =
        expectedStepSum N α inhab p q stepOp c1 - expectedStepSum N α inhab p q stepOp c2
  | 0, _, _, _, _, _, _, _, _, _ => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, stepOp, c1, c2 => by
      dsimp only [expectedStepSum]
      rw [expectedStepSum_sub n (fun i => α i.castSucc)]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring

lemma expectedStepSum_mono :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ), IsProbDist p → IsProbDist q →
      ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ)),
      (∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))) →
      ∀ (c1 c2 : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ) → ℝ),
      (∀ i p0 q0, IsProbDist p0 → IsProbDist q0 →
        c1 i p0 q0 (stepOp i p0 q0) ≤ c2 i p0 q0 (stepOp i p0 q0)) →
      expectedStepSum N α inhab p q stepOp c1 ≤ expectedStepSum N α inhab p q stepOp c2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => le_rfl
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp, c1, c2, hle => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => ?_, ?_⟩
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg (hp.1 _) (hp_init.1 x)
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => ?_, ?_⟩
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg (hq.1 _) (hq_init.1 x')
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := (buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)).1
      have hih := expectedStepSum_mono n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
        (fun i => c1 i.castSucc) (fun i => c2 i.castSucc)
        (fun i p0 q0 hp0 hq0 => hle i.castSucc p0 q0 hp0 hq0)
      have htail : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * c1 (Fin.last n) (p_step xy.1) (q_step xy.2)
            (stepOp (Fin.last n) (p_step xy.1) (q_step xy.2)) ≤
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * c2 (Fin.last n) (p_step xy.1) (q_step xy.2)
            (stepOp (Fin.last n) (p_step xy.1) (q_step xy.2)) :=
        Finset.sum_le_sum (fun xy _ => mul_le_mul_of_nonneg_left
          (hle (Fin.last n) (p_step xy.1) (q_step xy.2) (hp_s xy.1) (hq_s xy.2))
          (hγ_init.1 xy))
      dsimp only [expectedStepSum]
      exact add_le_add hih htail

lemma expectedStepSum_const :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ), IsProbDist p → IsProbDist q →
      ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ)),
      (∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))) →
      ∀ (f : Fin N → ℝ),
      expectedStepSum N α inhab p q stepOp (fun i _ _ _ => f i) = ∑ i : Fin N, f i
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := (buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)).1
      dsimp only [expectedStepSum]
      rw [expectedStepSum_const n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0) (fun i => f i.castSucc)]
      rw [← Finset.sum_mul, hγ_init.2, one_mul, Fin.sum_univ_castSucc]

lemma expectedStepSum_entropy_left :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))),
      expectedStepSum N α inhab p q stepOp (fun _ p0 _ _ => shannonEntropy p0) =
        shannonEntropy p
  | 0, α, _, _, _, p, _, hp, _, _, _, _, _ => by
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hp1 : p x0 = 1 := by
        have h := hp.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hH0 : shannonEntropy p = 0 := by
        unfold shannonEntropy
        rw [Finset.sum_eq_single x0]
        · simp [hp1, log2_one]
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp [expectedStepSum, hH0]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc) (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
      let eSwap : ((∀ i : Fin n, α i.castSucc) × α (Fin.last n)) ≃ (∀ i, α i) :=
        (Equiv.prodComm _ _).trans e
      have hjoint : IsProbDist (fun xa => p (eSwap xa)) := ⟨fun _ => hp.1 _,
        (Fintype.sum_equiv eSwap _ _ (fun _ => rfl)).trans hp.2⟩
      have hch := entropy_chain_rule hjoint
      have hinv : shannonEntropy (fun xa => p (eSwap xa)) = shannonEntropy p :=
        shannonEntropy_equiv_invariant eSwap p
      have hml_eq : margLeft (fun xa => p (eSwap xa)) = p_init := by
        ext x; rfl
      rw [hinv, hml_eq] at hch
      have hlast : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * shannonEntropy (p_step xy.1) =
          ∑ x : ∀ i : Fin n, α i.castSucc,
            p_init x * shannonEntropy (condProb (fun xa => p (eSwap xa)) x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hmx : ∑ x' : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = p_init x := by
          rw [← hγ_init.2.1]; rfl
        dsimp only
        rw [← Finset.sum_mul, hmx]
        by_cases hx : p_init x = 0
        · simp [hx]
        · congr 2
          ext a
          dsimp only [p_step, condProb]
          rw [hml_eq]
          simp [hx, eSwap]
      dsimp only [expectedStepSum]
      rw [expectedStepSum_entropy_left n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0), hlast, ← hch]

lemma expectedStepSum_entropy_right :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))),
      expectedStepSum N α inhab p q stepOp (fun _ _ q0 _ => shannonEntropy q0) =
        shannonEntropy q
  | 0, α, _, _, _, _, q, _, hq, _, _, _, _ => by
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hq1 : q x0 = 1 := by
        have h := hq.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hH0 : shannonEntropy q = 0 := by
        unfold shannonEntropy
        rw [Finset.sum_eq_single x0]
        · simp [hq1, log2_one]
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp [expectedStepSum, hH0]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc) (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
      let eSwap : ((∀ i : Fin n, α i.castSucc) × α (Fin.last n)) ≃ (∀ i, α i) :=
        (Equiv.prodComm _ _).trans e
      have hjoint : IsProbDist (fun xa => q (eSwap xa)) := ⟨fun _ => hq.1 _,
        (Fintype.sum_equiv eSwap _ _ (fun _ => rfl)).trans hq.2⟩
      have hch := entropy_chain_rule hjoint
      have hinv : shannonEntropy (fun xa => q (eSwap xa)) = shannonEntropy q :=
        shannonEntropy_equiv_invariant eSwap q
      have hmr_eq : margLeft (fun xa => q (eSwap xa)) = q_init := by
        ext x'; rfl
      rw [hinv, hmr_eq] at hch
      have hlast : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * shannonEntropy (q_step xy.2) =
          ∑ x' : ∀ i : Fin n, α i.castSucc,
            q_init x' * shannonEntropy (condProb (fun xa => q (eSwap xa)) x') := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        have hmx : ∑ x : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = q_init x' := by
          rw [← hγ_init.2.2.1]; rfl
        dsimp only
        rw [← Finset.sum_mul, hmx]
        by_cases hx' : q_init x' = 0
        · simp [hx']
        · congr 2
          ext b
          dsimp only [q_step, condProb]
          rw [hmr_eq]
          simp [hx', eSwap]
      dsimp only [expectedStepSum]
      rw [expectedStepSum_entropy_right n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0), hlast, ← hch]

lemma expectedStepSum_pair_eval :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ i : Fin N, α i × α i → ℝ),
      let γ := buildStepCoupling N α inhab p q stepOp
      (∑ uv : (∀ i, α i) × (∀ i, α i), γ uv * ∑ i : Fin N, f i (uv.1 i, uv.2 i)) =
        expectedStepSum N α inhab p q stepOp (fun i _ _ κ => ∑ ab, κ ab * f i ab)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => ?_, ?_⟩
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg (hp.1 _) (hp_init.1 x)
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => ?_, ?_⟩
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg (hq.1 _) (hq_init.1 x')
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      let γ := buildStepCoupling (n + 1) α inhab p q stepOp
      let he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hγ_eval : ∀ a b x x',
          γ (e (a, x), e (b, x')) =
            γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b) := by
        intro a b x x'
        change γ_init ((e.symm (e (a, x))).2, (e.symm (e (b, x'))).2) *
          stepOp (Fin.last n) (p_step (e.symm (e (a, x))).2)
            (q_step (e.symm (e (b, x'))).2)
            ((e.symm (e (a, x))).1, (e.symm (e (b, x'))).1) = _
        simp [e.symm_apply_apply]
      have hsplit_u :
          ∑ uv : (∀ i, α i) × (∀ i, α i), γ uv * ∑ i : Fin (n + 1), f i (uv.1 i, uv.2 i) =
          (∑ uv : (∀ i, α i) × (∀ i, α i),
            γ uv * ∑ i : Fin n, f i.castSucc (uv.1 i.castSucc, uv.2 i.castSucc)) +
          ∑ uv : (∀ i, α i) × (∀ i, α i),
            γ uv * f (Fin.last n) (uv.1 (Fin.last n), uv.2 (Fin.last n)) := by
        simp_rw [Fin.sum_univ_castSucc, mul_add, Finset.sum_add_distrib]
      have hpref : ∑ uv : (∀ i, α i) × (∀ i, α i), γ uv *
            ∑ i : Fin n, f i.castSucc (uv.1 i.castSucc, uv.2 i.castSucc) =
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            γ_init xy * ∑ i : Fin n, f i.castSucc (xy.1 i, xy.2 i) := by
        rw [← Equiv.sum_comp he_prod, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        have hprod_eq : ∀ a x b x', he_prod ((a, x), (b, x')) = (e (a, x), e (b, x')) :=
          fun _ _ _ _ => by dsimp [he_prod]; rfl
        simp_rw [hprod_eq]
        have hreord : (∑ a : α (Fin.last n), ∑ x : ∀ i : Fin n, α i.castSucc,
            ∑ b : α (Fin.last n), ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ (e (a, x), e (b, x')) *
                ∑ i : Fin n, f i.castSucc ((e (a, x)) i.castSucc, (e (b, x')) i.castSucc)) =
            ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x'))) *
                ∑ i : Fin n, f i.castSucc (x i, x' i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          have hpt : ∀ a b, γ (e (a, x), e (b, x')) *
              ∑ i : Fin n, f i.castSucc ((e (a, x)) i.castSucc, (e (b, x')) i.castSucc) =
              γ (e (a, x), e (b, x')) * ∑ i : Fin n, f i.castSucc (x i, x' i) := by
            intro a b
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [e]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          simp_rw [hpt, ← Finset.sum_mul]
        rw [hreord, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
        congr 1
        simp_rw [hγ_eval, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type,
          (hstepOp (Fin.last n) (p_step x) (q_step x') (hp_s x) (hq_s x')).1.2, mul_one]
      have hlast : ∑ uv : (∀ i, α i) × (∀ i, α i),
            γ uv * f (Fin.last n) (uv.1 (Fin.last n), uv.2 (Fin.last n)) =
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            γ_init xy * ∑ ab : α (Fin.last n) × α (Fin.last n),
              stepOp (Fin.last n) (p_step xy.1) (q_step xy.2) ab * f (Fin.last n) ab := by
        rw [← Equiv.sum_comp he_prod, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        have hprod_eq : ∀ a x b x', he_prod ((a, x), (b, x')) = (e (a, x), e (b, x')) :=
          fun _ _ _ _ => by dsimp [he_prod]; rfl
        simp_rw [hprod_eq]
        rw [Finset.sum_comm]
        have hreord : (∑ x : ∀ i : Fin n, α i.castSucc, ∑ a : α (Fin.last n),
            ∑ b : α (Fin.last n), ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ (e (a, x), e (b, x')) *
                f (Fin.last n) ((e (a, x)) (Fin.last n), (e (b, x')) (Fin.last n))) =
            ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ_init (x, x') * ∑ ab : α (Fin.last n) × α (Fin.last n),
                stepOp (Fin.last n) (p_step x) (q_step x') ab * f (Fin.last n) ab := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          have hcomm1 : (∑ a : α (Fin.last n), ∑ b : α (Fin.last n),
              γ (e (a, x), e (b, x')) *
                f (Fin.last n) ((e (a, x)) (Fin.last n), (e (b, x')) (Fin.last n))) =
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n),
                γ (e (a, x), e (b, x')) * f (Fin.last n) (a, b) := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
            dsimp [e]
            rw [Fin.snoc_last, Fin.snoc_last]
          rw [hcomm1, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => by rw [hγ_eval, mul_assoc]))
        rw [hreord, Fintype.sum_prod_type]
      dsimp only
      dsimp only [γ] at hsplit_u hpref hlast
      rw [hsplit_u, hpref, hlast]
      dsimp only [expectedStepSum]
      rw [expectedStepSum_pair_eval n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0) (fun i => f i.castSucc)]

private lemma transportStepCoupling_prop {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (step : (β → ℝ) → (β → ℝ) → (β × β → ℝ))
    {ρ : ℝ}
    (hstep : ∀ (p' q' : β → ℝ), IsProbDist p' → IsProbDist q' →
      let κ := step p' q'
      IsProbDist κ ∧ margLeft κ = p' ∧ margRight κ = q' ∧
      (∀ f g : β → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p' f * probVar q' g)))
    {p0 q0 : α → ℝ} (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let p' : β → ℝ := fun b => p0 (e.symm b)
    let q' : β → ℝ := fun b => q0 (e.symm b)
    let κ : α × α → ℝ := fun ab => step p' q' (e ab.1, e ab.2)
    IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
    (∀ f g : α → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)) := by
  intro p' q' κ
  have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
    (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
  have hq' : IsProbDist q' := ⟨fun _ => hq0.1 _,
    (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hq0.2⟩
  obtain ⟨hκ', hml', hmr', hcov'⟩ := hstep p' q' hp' hq'
  have hκ : IsProbDist κ := ⟨fun _ => hκ'.1 _,
    (Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun _ => rfl)).trans hκ'.2⟩
  have hml : margLeft κ = p0 := by
    ext a
    unfold margLeft
    change ∑ a2 : α, step p' q' (e a, e a2) = p0 a
    rw [Fintype.sum_equiv e (fun a2 => step p' q' (e a, e a2)) (fun b2 => step p' q' (e a, b2))
      (fun _ => rfl)]
    have h1 := congrFun hml' (e a)
    dsimp [margLeft] at h1
    rw [h1]
    simp [p']
  have hmr : margRight κ = q0 := by
    ext a2
    unfold margRight
    change ∑ a1 : α, step p' q' (e a1, e a2) = q0 a2
    rw [Fintype.sum_equiv e (fun a1 => step p' q' (e a1, e a2)) (fun b1 => step p' q' (b1, e a2))
      (fun _ => rfl)]
    have h1 := congrFun hmr' (e a2)
    dsimp [margRight] at h1
    rw [h1]
    simp [q']
  have hcov : ∀ f g : α → ℝ,
      |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g) := by
    intro f g
    let f' : β → ℝ := fun b => f (e.symm b)
    let g' : β → ℝ := fun b => g (e.symm b)
    have hef : probExp p0 f = probExp p' f' :=
      Fintype.sum_equiv e _ _ (fun a => by simp [p', f'])
    have heg : probExp q0 g = probExp q' g' :=
      Fintype.sum_equiv e _ _ (fun a => by simp [q', g'])
    have hvf : probVar p0 f = probVar p' f' := by
      unfold probVar
      rw [hef]
      exact Fintype.sum_equiv e _ _ (fun a => by simp [p', f'])
    have hvg : probVar q0 g = probVar q' g' := by
      unfold probVar
      rw [heg]
      exact Fintype.sum_equiv e _ _ (fun a => by simp [q', g'])
    have hce : probCov κ f g = probCov (step p' q') f' g' := by
      unfold probCov
      rw [hml, hmr, hml', hmr', hef, heg]
      exact Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun ab => by
        dsimp only [κ, f', g']
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply])
    rw [hce, hvf, hvg]
    exact hcov' f' g'
  exact ⟨hκ, hml, hmr, hcov⟩

def stepAlpha (P : CompilerParams) (b : ℕ) (k : Fin (b * (P.lSig + 1))) : Type :=
  if k.1 % (P.lSig + 1) < P.lSig then Fin P.q else Fin P.T_tag

noncomputable instance stepAlphaFintype (P : CompilerParams) (b : ℕ)
    (k : Fin (b * (P.lSig + 1))) : Fintype (stepAlpha P b k) := by
  unfold stepAlpha
  split_ifs <;> infer_instance

instance stepAlphaDecidableEq (P : CompilerParams) (b : ℕ)
    (k : Fin (b * (P.lSig + 1))) : DecidableEq (stepAlpha P b k) := by
  unfold stepAlpha
  split_ifs <;> infer_instance

def stepAlphaInhab (P : CompilerParams) (b : ℕ) (k : Fin (b * (P.lSig + 1))) :
    stepAlpha P b k := by
  unfold stepAlpha
  split_ifs
  · exact ⟨0, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩
  · exact ⟨0, P.T_tag_pos⟩

noncomputable def stepAlphaEquivSig (P : CompilerParams) (b : ℕ)
    {k : Fin (b * (P.lSig + 1))} (hk : k.1 % (P.lSig + 1) < P.lSig) :
    stepAlpha P b k ≃ Fin P.q :=
  Equiv.cast (by unfold stepAlpha; simp [hk])

noncomputable def stepAlphaEquivTag (P : CompilerParams) (b : ℕ)
    {k : Fin (b * (P.lSig + 1))} (hk : ¬ k.1 % (P.lSig + 1) < P.lSig) :
    stepAlpha P b k ≃ Fin P.T_tag :=
  Equiv.cast (by unfold stepAlpha; simp [hk])

noncomputable def mainM0Equiv (P : CompilerParams) :
    Fin P.M0 ≃ (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag where
  toFun m := (mainRaw P m.1, mainSig P m.1, mainTag P m.1)
  invFun rst := mainIdxEncode P rst.1 rst.2.1 rst.2.2
  left_inv m := mainIdxEncode_eta P m
  right_inv rst := by
    refine Prod.ext (funext fun r => ?_) (Prod.ext (funext fun r => ?_) ?_)
    · exact mainRaw_mainIdxEncode P rst.1 rst.2.1 rst.2.2 r
    · exact mainSig_mainIdxEncode P rst.1 rst.2.1 rst.2.2 r
    · exact mainTag_mainIdxEncode P rst.1 rst.2.1 rst.2.2

noncomputable def stepTupleEquiv (P : CompilerParams) (b : ℕ) :
    (Fin b → (Fin P.lSig → Fin P.q) × Fin P.T_tag) ≃
      (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) where
  toFun f k :=
    let i : Fin b := ⟨k.1 / (P.lSig + 1),
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩
    let s := k.1 % (P.lSig + 1)
    if hs : s < P.lSig then
      (stepAlphaEquivSig P b hs).symm ((f i).1 ⟨s, hs⟩)
    else
      (stepAlphaEquivTag P b hs).symm (f i).2
  invFun y i :=
    (fun ℓ =>
      let k : Fin (b * (P.lSig + 1)) := ⟨i.1 * (P.lSig + 1) + ℓ.1, by
        calc
          i.1 * (P.lSig + 1) + ℓ.1 < i.1 * (P.lSig + 1) + (P.lSig + 1) := by
            have := ℓ.2; omega
          _ = (i.1 + 1) * (P.lSig + 1) := by ring
          _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩
      have hs : k.1 % (P.lSig + 1) < P.lSig := by
        have hlt : ℓ.1 < P.lSig + 1 := Nat.lt_succ_of_lt ℓ.2
        dsimp [k]
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        exact ℓ.2
      stepAlphaEquivSig P b hs (y k),
    let k : Fin (b * (P.lSig + 1)) := ⟨i.1 * (P.lSig + 1) + P.lSig, by
      calc
        i.1 * (P.lSig + 1) + P.lSig < i.1 * (P.lSig + 1) + (P.lSig + 1) := by omega
        _ = (i.1 + 1) * (P.lSig + 1) := by ring
        _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩
    have hns : ¬ k.1 % (P.lSig + 1) < P.lSig := by
      dsimp [k]
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    stepAlphaEquivTag P b hns (y k))
  left_inv f := by
    funext i
    refine Prod.ext (funext fun ℓ => ?_) ?_
    · have hℓ_lt : ℓ.1 < P.lSig + 1 := Nat.lt_succ_of_lt ℓ.2
      have hdiv : (i.1 * (P.lSig + 1) + ℓ.1) / (P.lSig + 1) = i.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hℓ_lt, zero_add]
      have hmod : (i.1 * (P.lSig + 1) + ℓ.1) % (P.lSig + 1) = ℓ.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ_lt]
      dsimp only
      split_ifs with hs
      · have hi_eq : (⟨(i.1 * (P.lSig + 1) + ℓ.1) / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by
              calc
                i.1 * (P.lSig + 1) + ℓ.1 < (i.1 + 1) * (P.lSig + 1) := by
                  have := ℓ.2; nlinarith
                _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2)
              (Nat.mul_comm b (P.lSig + 1)))⟩ : Fin b) = i :=
          Fin.ext hdiv
        simp only [Equiv.apply_symm_apply]
        have hℓ_eq : (⟨(i.1 * (P.lSig + 1) + ℓ.1) % (P.lSig + 1), hs⟩ : Fin P.lSig) = ℓ :=
          Fin.ext hmod
        rw [hi_eq, hℓ_eq]
      · exfalso; apply hs; rw [hmod]; exact ℓ.2
    · have hdiv : (i.1 * (P.lSig + 1) + P.lSig) / (P.lSig + 1) = i.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega : P.lSig < P.lSig + 1), zero_add]
      have hmod : (i.1 * (P.lSig + 1) + P.lSig) % (P.lSig + 1) = P.lSig := by
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      split_ifs with hs
      · exfalso; rw [hmod] at hs; omega
      · have hi_eq : (⟨(i.1 * (P.lSig + 1) + P.lSig) / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by
              calc
                i.1 * (P.lSig + 1) + P.lSig < (i.1 + 1) * (P.lSig + 1) := by nlinarith
                _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2)
              (Nat.mul_comm b (P.lSig + 1)))⟩ : Fin b) = i :=
          Fin.ext hdiv
        simp only [Equiv.apply_symm_apply]
        rw [hi_eq]
  right_inv y := by
    funext k
    dsimp only
    by_cases hs : k.1 % (P.lSig + 1) < P.lSig
    · simp only [hs, ↓reduceDIte]
      have hmod : (k.1 / (P.lSig + 1) * (P.lSig + 1) + k.1 % (P.lSig + 1)) = k.1 := by
        rw [mul_comm]; exact Nat.div_add_mod k.1 (P.lSig + 1)
      have hk_eq : (⟨k.1 / (P.lSig + 1) * (P.lSig + 1) + k.1 % (P.lSig + 1), by
          calc
            k.1 / (P.lSig + 1) * (P.lSig + 1) + k.1 % (P.lSig + 1) = k.1 := hmod
            _ < b * (P.lSig + 1) := k.2⟩ : Fin (b * (P.lSig + 1))) = k := by
        ext; exact hmod
      have hcast : ∀ (k' : Fin (b * (P.lSig + 1))) (hk : k' = k)
          (h1 : k'.1 % (P.lSig + 1) < P.lSig),
          (stepAlphaEquivSig P b hs).symm (stepAlphaEquivSig P b h1 (y k')) = y k := by
        rintro k' rfl h1
        exact Equiv.symm_apply_apply _ _
      exact hcast _ hk_eq _
    · simp only [hs, ↓reduceDIte]
      have hmod_val : k.1 % (P.lSig + 1) = P.lSig := by
        have hlt := Nat.mod_lt k.1 (by omega : 0 < P.lSig + 1)
        omega
      have hk_eq : (⟨k.1 / (P.lSig + 1) * (P.lSig + 1) + P.lSig, by
          calc
            k.1 / (P.lSig + 1) * (P.lSig + 1) + P.lSig =
                (P.lSig + 1) * (k.1 / (P.lSig + 1)) + k.1 % (P.lSig + 1) := by
              rw [hmod_val, mul_comm]
            _ = k.1 := Nat.div_add_mod k.1 (P.lSig + 1)
            _ < b * (P.lSig + 1) := k.2⟩ : Fin (b * (P.lSig + 1))) = k := by
        ext
        dsimp only
        have h_step : k.1 / (P.lSig + 1) * (P.lSig + 1) + P.lSig =
            k.1 / (P.lSig + 1) * (P.lSig + 1) + k.1 % (P.lSig + 1) :=
          congrArg (k.1 / (P.lSig + 1) * (P.lSig + 1) + ·) hmod_val.symm
        rw [h_step, mul_comm]
        exact Nat.div_add_mod k.1 (P.lSig + 1)
      have hcast : ∀ (k' : Fin (b * (P.lSig + 1))) (hk : k' = k)
          (h1 : ¬ k'.1 % (P.lSig + 1) < P.lSig),
          (stepAlphaEquivTag P b hs).symm (stepAlphaEquivTag P b h1 (y k')) = y k := by
        rintro k' rfl h1
        exact Equiv.symm_apply_apply _ _
      exact hcast _ hk_eq _

noncomputable def rawFiberEquiv (P : CompilerParams) (b : ℕ) :
    Word P.M0 b ≃
      (Fin b → Fin 4 → Fin P.q) × (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) :=
  let e1 : Word P.M0 b ≃ (Fin b → (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag) :=
    Equiv.piCongrRight (fun _ => mainM0Equiv P)
  let e2 : (Fin b → (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag) ≃
      (Fin b → Fin 4 → Fin P.q) × (Fin b → (Fin P.lSig → Fin P.q) × Fin P.T_tag) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  e1.trans (e2.trans (Equiv.prodCongr (Equiv.refl _) (stepTupleEquiv P b)))

private lemma pair_contact_two_point_lower (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (m1 m2 : Fin P.M0) (hraw : ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r) :
    (P.B : ℝ) * (if mainTag P m1.1 ≠ mainTag P m2.1 then (1 : ℝ) else 0) +
      (1 / 2 : ℝ) * ∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℝ) *
        (if mainSig P m1.1 ℓ ≠ mainSig P m2.1 ℓ then (1 : ℝ) else 0) ≤
      mainG T P (fun m => (1 / 2 : ℝ) * (if m = m1 then 1 else 0) +
        (1 / 2 : ℝ) * (if m = m2 then 1 else 0)) := by
  let p_main : Fin P.M0 → ℝ := fun m =>
    (1 / 2 : ℝ) * (if m = m1 then 1 else 0) + (1 / 2 : ℝ) * (if m = m2 then 1 else 0)
  have hp_main : IsProbDist p_main := ⟨fun m => by dsimp [p_main]; split_ifs <;> norm_num, by
    dsimp [p_main]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    norm_num⟩
  by_cases hm_eq : m1 = m2
  · subst hm_eq
    have htag0 : (if mainTag P m1.1 ≠ mainTag P m1.1 then (1 : ℝ) else 0) = 0 := by simp
    have hsig0 : ∀ ℓ : Fin P.lSig,
        (if mainSig P m1.1 ℓ ≠ mainSig P m1.1 ℓ then (1 : ℝ) else 0) = 0 := fun ℓ => by simp
    rw [htag0, mul_zero, zero_add]
    simp_rw [hsig0, mul_zero, Finset.sum_const_zero, mul_zero]
    exact (mainG_bounds T P hm hn hr hp_main).1
  · have hm_ne : m1.1 ≠ m2.1 := fun h => hm_eq (Fin.ext h)
    have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    have hM0_pos : 0 < P.M0 := by
      unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
    have hpair_lt : m1.1 * P.M0 + m2.1 < P.M0 * P.M0 := by
      calc
        m1.1 * P.M0 + m2.1 < m1.1 * P.M0 + P.M0 := Nat.add_lt_add_left m2.2 _
        _ = (m1.1 + 1) * P.M0 := by ring
        _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ m1.2
    let qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q) := ⟨m1.1 * P.M0 + m2.1, by omega⟩
    have hdiv : qIdx.1 / P.M0 = m1.1 := by
      dsimp [qIdx]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hM0_pos,
        Nat.div_eq_of_lt m2.2, zero_add]
    have hmod : qIdx.1 % P.M0 = m2.1 := by
      dsimp [qIdx]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m2.2]
    have hcond : qIdx.1 / P.M0 ≠ qIdx.1 % P.M0 ∧
        (∀ r : Fin 4, mainRaw P (qIdx.1 / P.M0) r = mainRaw P (qIdx.1 % P.M0) r) := by
      rw [hdiv, hmod]; exact ⟨hm_ne, hraw⟩
    have hge_q : (pairHeightQ P m1.1 m2.1 : ℝ) ≤ mainBayesLoss T P qIdx p_main := by
      unfold mainBayesLoss
      refine Finset.le_inf' (fin_univ_nonempty hq_pos) _ (fun aM _ => ?_)
      have hsplit_sum : ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ) =
          (1 / 2 : ℝ) * (mainQuestionCostQ T P m1.1 qIdx.1 aM.1 : ℝ) +
          (1 / 2 : ℝ) * (mainQuestionCostQ T P m2.1 qIdx.1 aM.1 : ℝ) := by
        dsimp [p_main]
        have hpt : ∀ m : Fin P.M0,
            ((1 / 2 : ℝ) * (if m = m1 then 1 else 0) + (1 / 2 : ℝ) * (if m = m2 then 1 else 0)) *
              (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ) =
            (if m = m1 then (1 / 2 : ℝ) * (mainQuestionCostQ T P m1.1 qIdx.1 aM.1 : ℝ) else 0) +
            (if m = m2 then (1 / 2 : ℝ) * (mainQuestionCostQ T P m2.1 qIdx.1 aM.1 : ℝ) else 0) := by
          intro m
          by_cases h1 : m = m1 <;> by_cases h2 : m = m2
          · exfalso; exact hm_eq (h1.symm.trans h2)
          · subst h1; simp [h2]
          · subst h2; simp [h1]
          · simp [h1, h2]
        rw [Finset.sum_congr rfl (fun m _ => hpt m), Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp
      rw [hsplit_sum]
      have hq_lt : qIdx.1 < P.M0 * P.M0 := hpair_lt
      have hcond' : m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r :=
        ⟨hm_ne, hraw⟩
      by_cases ha0 : aM.1 = 0
      · have hc1 : mainQuestionCostQ T P m1.1 qIdx.1 aM.1 = 2 * pairHeightQ P m1.1 m2.1 := by
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          rw [hdiv, hmod, eq_true hcond']
          simp only [↓reduceIte]
          split_ifs with h_if
          · rfl
          · exact (h_if (Or.inl ⟨ha0, rfl⟩)).elim
        have hc2 : mainQuestionCostQ T P m2.1 qIdx.1 aM.1 = 0 := by
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          rw [hdiv, hmod, eq_true hcond']
          simp only [↓reduceIte]
          split_ifs with h_if
          · rcases h_if with ⟨_, h⟩ | ⟨hlt, _⟩
            · exact (hm_ne h.symm).elim
            · omega
          · rfl
        rw [hc1, hc2]; push_cast; ring_nf; exact le_rfl
      · have ha0_pos : 0 < aM.1 := Nat.pos_of_ne_zero ha0
        have hc1 : mainQuestionCostQ T P m1.1 qIdx.1 aM.1 = 0 := by
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          rw [hdiv, hmod, eq_true hcond']
          simp only [↓reduceIte]
          split_ifs with h_if
          · rcases h_if with ⟨hz, _⟩ | ⟨_, h⟩
            · exact (ha0 hz).elim
            · exact (hm_ne h).elim
          · rfl
        have hc2 : mainQuestionCostQ T P m2.1 qIdx.1 aM.1 = 2 * pairHeightQ P m1.1 m2.1 := by
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          rw [hdiv, hmod, eq_true hcond']
          simp only [↓reduceIte]
          split_ifs with h_if
          · rfl
          · exact (h_if (Or.inr ⟨ha0_pos, rfl⟩)).elim
        rw [hc1, hc2]; push_cast; ring_nf; exact le_rfl
    have hsup : mainBayesLoss T P qIdx p_main ≤ mainG T P p_main := by
      unfold mainG
      exact Finset.le_sup' (fun q => mainBayesLoss T P q p_main) (Finset.mem_univ qIdx)
    have hpair_eq : (pairHeightQ P m1.1 m2.1 : ℝ) =
        (P.B : ℝ) + (1 / 2 : ℝ) * ∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℝ) *
          (if mainSig P m1.1 ℓ ≠ mainSig P m2.1 ℓ then (1 : ℝ) else 0) := by
      unfold pairHeightQ
      push_cast
      congr 1; congr 1
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      by_cases h : mainSig P m1.1 ℓ = mainSig P m2.1 ℓ <;> simp [h]
    have htag_le : (P.B : ℝ) * (if mainTag P m1.1 ≠ mainTag P m2.1 then (1 : ℝ) else 0) ≤
        (P.B : ℝ) := by
      split_ifs <;> linarith [(Nat.cast_nonneg P.B : (0 : ℝ) ≤ (P.B : ℝ))]
    linarith

noncomputable def sigCouplingFn (q : ℕ) (p' q' : Fin q → ℝ) : Fin q × Fin q → ℝ := by
  classical
  exact if h : IsProbDist p' ∧ IsProbDist q' ∧ ∃ c : Fin q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c then
    antiCenterCoupling (Classical.choose h.2.2) p' q'
  else
    fun xy => p' xy.1 * q' xy.2

noncomputable def tagCouplingFn (T_tag : ℕ) (p' q' : Fin T_tag → ℝ) :
    Fin T_tag × Fin T_tag → ℝ := by
  classical
  exact if h : IsProbDist p' ∧ IsProbDist q' ∧
      (∀ t : Fin T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin T_tag, q' t ≤ 1 / 4) then
    Classical.choose (low_corr_tag_coupling h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    fun xy => p' xy.1 * q' xy.2

private lemma sigCouplingFn_prop {q : ℕ} (p' q' : Fin q → ℝ)
    (hp' : IsProbDist p') (hq' : IsProbDist q') :
    let κ := sigCouplingFn q p' q'
    IsProbDist κ ∧ margLeft κ = p' ∧ margRight κ = q' ∧
    (∀ f g : Fin q → ℝ,
      |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p' f * probVar q' g)) := by
  intro κ
  by_cases h : IsProbDist p' ∧ IsProbDist q' ∧ ∃ c : Fin q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c
  · have hc := Classical.choose_spec h.2.2
    have hprop := antiCenterCoupling_prop (Classical.choose h.2.2) hp' hq' hc.1 hc.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [κ, sigCouplingFn]; rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (hprop (fun _ => 0) (fun _ => 0)).1
    · ext x; dsimp only [κ, sigCouplingFn]; rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (hprop (fun _ => 0) (fun _ => 0)).2.1 x
    · ext y; dsimp only [κ, sigCouplingFn]; rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (hprop (fun _ => 0) (fun _ => 0)).2.2.1 y
    · intro f g
      have hcov := (hprop f g).2.2.2.2
      have hvar_nn : 0 ≤ probVar p' f * probVar q' g :=
        mul_nonneg (probVar_nonneg hp'.1 f) (probVar_nonneg hq'.1 g)
      have hsq_nn : 0 ≤ Real.sqrt (probVar p' f * probVar q' g) := Real.sqrt_nonneg _
      have heq_κ : κ = antiCenterCoupling (Classical.choose h.2.2) p' q' := by
        dsimp only [κ, sigCouplingFn]; rw [dite_eq_left_of_eq_true (eq_true h)]
      rw [heq_κ]
      linarith
  · have heq_κ : κ = fun xy => p' xy.1 * q' xy.2 := by
      dsimp only [κ, sigCouplingFn]; rw [dite_eq_right_of_eq_false (eq_false h)]
    rw [heq_κ]
    refine ⟨(indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.2.1, ?_⟩
    intro f g
    rw [(indep_coupling_corr hp' hq' f g).2.2.2, abs_zero]
    positivity

private lemma tagCouplingFn_prop {T_tag : ℕ} (p' q' : Fin T_tag → ℝ)
    (hp' : IsProbDist p') (hq' : IsProbDist q') :
    let κ := tagCouplingFn T_tag p' q'
    IsProbDist κ ∧ margLeft κ = p' ∧ margRight κ = q' ∧
    (∀ f g : Fin T_tag → ℝ,
      |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p' f * probVar q' g)) := by
  intro κ
  by_cases h : IsProbDist p' ∧ IsProbDist q' ∧
      (∀ t : Fin T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin T_tag, q' t ≤ 1 / 4)
  · have hspec := Classical.choose_spec (low_corr_tag_coupling h.1 h.2.1 h.2.2.1 h.2.2.2)
    have heq_κ : κ = Classical.choose (low_corr_tag_coupling h.1 h.2.1 h.2.2.1 h.2.2.2) := by
      dsimp only [κ, tagCouplingFn]; rw [dite_eq_left_of_eq_true (eq_true h)]
    rw [heq_κ]
    refine ⟨hspec.1, funext hspec.2.1, funext hspec.2.2.1, fun f g =>
      low_corr_tag_single_step h.1 h.2.1 h.2.2.1 h.2.2.2 hspec.1 hspec.2.1 hspec.2.2.1
        hspec.2.2.2.2 f g⟩
  · have heq_κ : κ = fun xy => p' xy.1 * q' xy.2 := by
      dsimp only [κ, tagCouplingFn]; rw [dite_eq_right_of_eq_false (eq_false h)]
    rw [heq_κ]
    refine ⟨(indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.2.1, ?_⟩
    intro f g
    rw [(indep_coupling_corr hp' hq' f g).2.2.2, abs_zero]
    positivity

noncomputable def permTestStepOp (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool) :
    ∀ (k : Fin (b * (P.lSig + 1))),
      (stepAlpha P b k → ℝ) → (stepAlpha P b k → ℝ) → (stepAlpha P b k × stepAlpha P b k → ℝ) :=
  fun k p0 q0 =>
    let i : Fin b := ⟨k.1 / (P.lSig + 1),
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩
    if mask i then
      if hs : k.1 % (P.lSig + 1) < P.lSig then
        let e := stepAlphaEquivSig P b hs
        fun ab => sigCouplingFn P.q (fun x => p0 (e.symm x)) (fun x => q0 (e.symm x))
          (e ab.1, e ab.2)
      else
        let e := stepAlphaEquivTag P b hs
        fun ab => tagCouplingFn P.T_tag (fun x => p0 (e.symm x)) (fun x => q0 (e.symm x))
          (e ab.1, e ab.2)
    else
      fun ab => p0 ab.1 * q0 ab.2

lemma permTestStepOp_prop (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (p0 q0 : stepAlpha P b k → ℝ)
    (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let κ := permTestStepOp P b mask k p0 q0
    IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
    (∀ f g : stepAlpha P b k → ℝ,
      |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p0 f * probVar q0 g)) := by
  intro κ
  let i : Fin b := ⟨k.1 / (P.lSig + 1),
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩
  by_cases hm : mask i = true
  · by_cases hs : k.1 % (P.lSig + 1) < P.lSig
    · have heq : κ = fun ab => sigCouplingFn P.q
          (fun x => p0 ((stepAlphaEquivSig P b hs).symm x))
          (fun x => q0 ((stepAlphaEquivSig P b hs).symm x))
          ((stepAlphaEquivSig P b hs) ab.1, (stepAlphaEquivSig P b hs) ab.2) := by
        dsimp [κ, permTestStepOp]
        change (if mask i then if hs' : k.1 % (P.lSig + 1) < P.lSig then _ else _ else _) = _
        simp only [hm, hs, ↓reduceIte, ↓reduceDIte]
      rw [heq]
      exact transportStepCoupling_prop (stepAlphaEquivSig P b hs) (sigCouplingFn P.q)
        (fun p' q' => sigCouplingFn_prop p' q') hp0 hq0
    · have heq : κ = fun ab => tagCouplingFn P.T_tag
          (fun x => p0 ((stepAlphaEquivTag P b hs).symm x))
          (fun x => q0 ((stepAlphaEquivTag P b hs).symm x))
          ((stepAlphaEquivTag P b hs) ab.1, (stepAlphaEquivTag P b hs) ab.2) := by
        dsimp [κ, permTestStepOp]
        change (if mask i then if hs' : k.1 % (P.lSig + 1) < P.lSig then _ else _ else _) = _
        simp only [hm, hs, ↓reduceIte, ↓reduceDIte]
      rw [heq]
      exact transportStepCoupling_prop (stepAlphaEquivTag P b hs) (tagCouplingFn P.T_tag)
        (fun p' q' => tagCouplingFn_prop p' q') hp0 hq0
  · have hm_f : mask i = false := Bool.eq_false_iff.mpr hm
    have heq : κ = fun ab => p0 ab.1 * q0 ab.2 := by
      dsimp [κ, permTestStepOp]
      change (if mask i then _ else _) = _
      simp [hm_f]
    rw [heq]
    refine ⟨(indep_coupling_corr hp0 hq0 (fun _ => 0) (fun _ => 0)).1,
      (indep_coupling_corr hp0 hq0 (fun _ => 0) (fun _ => 0)).2.1,
      (indep_coupling_corr hp0 hq0 (fun _ => 0) (fun _ => 0)).2.2.1, ?_⟩
    intro f g
    rw [(indep_coupling_corr hp0 hq0 f g).2.2.2, abs_zero]
    positivity

noncomputable def prodStepEquiv (P : CompilerParams) (b : ℕ) :
    Fin b × Fin (P.lSig + 1) ≃ Fin (b * (P.lSig + 1)) where
  toFun is := ⟨is.1.1 * (P.lSig + 1) + is.2.1, by
    calc
      is.1.1 * (P.lSig + 1) + is.2.1 < is.1.1 * (P.lSig + 1) + (P.lSig + 1) :=
        Nat.add_lt_add_left is.2.2 _
      _ = (is.1.1 + 1) * (P.lSig + 1) := by ring
      _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ is.1.2⟩
  invFun k :=
    (⟨k.1 / (P.lSig + 1),
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩,
     ⟨k.1 % (P.lSig + 1), Nat.mod_lt _ (by omega)⟩)
  left_inv is := by
    ext <;> dsimp only
    · rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
        Nat.div_eq_of_lt is.2.2, zero_add]
    · rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt is.2.2]
  right_inv k := by ext; dsimp only; rw [mul_comm, Nat.div_add_mod]

lemma rawFiberEquiv_symm_mainRaw (P : CompilerParams) (b : ℕ)
    (R : Fin b → Fin 4 → Fin P.q)
    (y : ∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) (i : Fin b) :
    mainRaw P ((rawFiberEquiv P b).symm (R, y) i).1 = R i := by
  unfold rawFiberEquiv
  change mainRaw P ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)).1 = R i
  funext r
  exact mainRaw_mainIdxEncode P (R i) _ _ r

lemma rawFiberEquiv_symm_mainSig (P : CompilerParams) (b : ℕ)
    (R : Fin b → Fin 4 → Fin P.q)
    (y : ∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) (i : Fin b) (ℓ : Fin P.lSig)
    (hs : (prodStepEquiv P b (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig) :
    mainSig P ((rawFiberEquiv P b).symm (R, y) i).1 ℓ =
      stepAlphaEquivSig P b hs (y (prodStepEquiv P b (i, ℓ.castSucc))) := by
  unfold rawFiberEquiv
  change mainSig P ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)).1 ℓ = _
  rw [show ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)) =
      mainIdxEncode P (R i) ((stepTupleEquiv P b).symm y i).1
        ((stepTupleEquiv P b).symm y i).2 from rfl, mainSig_mainIdxEncode]
  dsimp [stepTupleEquiv]
  have hk_eq : (⟨i.1 * (P.lSig + 1) + ℓ.1, by
      calc
        i.1 * (P.lSig + 1) + ℓ.1 < i.1 * (P.lSig + 1) + (P.lSig + 1) := by
          have := ℓ.2; omega
        _ = (i.1 + 1) * (P.lSig + 1) := by ring
        _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩ : Fin (b * (P.lSig + 1))) =
      prodStepEquiv P b (i, ℓ.castSucc) := rfl
  have hcast : ∀ (k1 k2 : Fin (b * (P.lSig + 1))) (hk : k1 = k2)
      (h1 : k1.1 % (P.lSig + 1) < P.lSig) (h2 : k2.1 % (P.lSig + 1) < P.lSig),
      stepAlphaEquivSig P b h1 (y k1) = stepAlphaEquivSig P b h2 (y k2) := by
    rintro k1 k2 rfl h1 h2; rfl
  exact hcast _ _ hk_eq _ hs

lemma rawFiberEquiv_symm_mainTag (P : CompilerParams) (b : ℕ)
    (R : Fin b → Fin 4 → Fin P.q)
    (y : ∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) (i : Fin b)
    (hns : ¬ (prodStepEquiv P b (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig) :
    mainTag P ((rawFiberEquiv P b).symm (R, y) i).1 =
      stepAlphaEquivTag P b hns (y (prodStepEquiv P b (i, Fin.last P.lSig))) := by
  unfold rawFiberEquiv
  change mainTag P ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)).1 = _
  rw [show ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)) =
      mainIdxEncode P (R i) ((stepTupleEquiv P b).symm y i).1
        ((stepTupleEquiv P b).symm y i).2 from rfl, mainTag_mainIdxEncode]
  dsimp [stepTupleEquiv]
  have hk_eq : (⟨i.1 * (P.lSig + 1) + P.lSig, by
      calc
        i.1 * (P.lSig + 1) + P.lSig < i.1 * (P.lSig + 1) + (P.lSig + 1) := by omega
        _ = (i.1 + 1) * (P.lSig + 1) := by ring
        _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩ : Fin (b * (P.lSig + 1))) =
      prodStepEquiv P b (i, Fin.last P.lSig) := rfl
  have hcast : ∀ (k1 k2 : Fin (b * (P.lSig + 1))) (hk : k1 = k2)
      (h1 : ¬ k1.1 % (P.lSig + 1) < P.lSig) (h2 : ¬ k2.1 % (P.lSig + 1) < P.lSig),
      stepAlphaEquivTag P b h1 (y k1) = stepAlphaEquivTag P b h2 (y k2) := by
    rintro k1 k2 rfl h1 h2; rfl
  exact hcast _ _ hk_eq _ hns

noncomputable def gibbsSigCenterProb (P : CompilerParams) (ℓ : Fin P.lSig) (c : Fin P.q)
    (x : Fin P.q) : ℝ :=
  (2 : ℝ) ^ (-(if x = c then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) / gibbsSigZ P ℓ

lemma gibbsSigCenterProb_prop (P : CompilerParams) (ℓ : Fin P.lSig) (c : Fin P.q)
    {p' : Fin P.q → ℝ} (hp' : IsProbDist p') :
    IsProbDist (gibbsSigCenterProb P ℓ c) ∧
    (∀ x, 0 < gibbsSigCenterProb P ℓ c x) ∧
    log2 (gibbsSigZ P ℓ) - shannonEntropy p' + (P.aSig ℓ.1 : ℝ) * (1 - p' c) =
      klDiv p' (gibbsSigCenterProb P ℓ c) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let cost : Fin P.q → ℝ := fun x => if x = c then 0 else (P.aSig ℓ.1 : ℝ)
  have hZ_eq : ∑ x : Fin P.q, (2 : ℝ) ^ (-cost x) = gibbsSigZ P ℓ := by
    unfold gibbsSigZ gibbsSigCost
    let e0 : Fin P.q := ⟨0, hq_pos⟩
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun x : Fin P.q => (2 : ℝ) ^ (-cost x))
      (Finset.mem_univ c)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))))
      (Finset.mem_univ e0)
    have hc_val : (2 : ℝ) ^ (-cost c) = 1 := by simp [cost]
    have he0_val : (2 : ℝ) ^ (-(if e0.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) = 1 := by
      simp [e0]
    have hr1 : ∑ x ∈ Finset.univ.erase c, (2 : ℝ) ^ (-cost x) =
        ((P.q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) := by
      have hpt : ∀ x ∈ Finset.univ.erase c, (2 : ℝ) ^ (-cost x) = (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) :=
        fun x hx => by simp [cost, (Finset.mem_erase.mp hx).1]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_fin, nsmul_eq_mul]
    have hr2 : ∑ e ∈ Finset.univ.erase e0,
        (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
        ((P.q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) := by
      have hpt : ∀ e ∈ Finset.univ.erase e0,
          (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
            (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) := fun e he => by
        have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
        simp [hne]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0),
        Finset.card_fin, nsmul_eq_mul]
    linarith
  have hZ_pos : 0 < gibbsSigZ P ℓ := by
    rw [← hZ_eq]
    exact Finset.sum_pos (fun _ _ => by positivity) (fin_univ_nonempty hq_pos)
  have hprob : IsProbDist (gibbsSigCenterProb P ℓ c) := ⟨fun _ => by
    unfold gibbsSigCenterProb; exact div_nonneg (by positivity) hZ_pos.le, by
    have hZ_eq' : ∑ x : Fin P.q, (2 : ℝ) ^ (-(if x = c then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
        gibbsSigZ P ℓ := hZ_eq
    unfold gibbsSigCenterProb; rw [← finset_sum_div, hZ_eq', div_self hZ_pos.ne']⟩
  have hpos : ∀ x, 0 < gibbsSigCenterProb P ℓ c x := fun x => by
    unfold gibbsSigCenterProb; exact div_pos (by positivity) hZ_pos
  have : Nonempty (Fin P.q) := ⟨c⟩
  have hkl := klDiv_gibbs_eq cost hp'
  have hkl_fun : (fun x : Fin P.q => (2 : ℝ) ^ (-cost x) / ∑ y : Fin P.q, (2 : ℝ) ^ (-cost y)) =
      gibbsSigCenterProb P ℓ c := by
    ext x; rw [hZ_eq]; rfl
  have hcost_exp : ∑ x : Fin P.q, p' x * cost x = (P.aSig ℓ.1 : ℝ) * (1 - p' c) := by
    have hpt : ∀ x : Fin P.q, p' x * cost x =
        (P.aSig ℓ.1 : ℝ) * (if x = c then 0 else p' x) := fun x => by
      dsimp [cost]
      by_cases h : x = c
      · simp [h]
      · simp [h]; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
    have hsum_er : ∑ x : Fin P.q, (if x = c then (0 : ℝ) else p' x) = 1 - p' c := by
      rw [← Finset.add_sum_erase Finset.univ (fun x => if x = c then (0 : ℝ) else p' x)
        (Finset.mem_univ c)]
      have h1 : (if c = c then (0 : ℝ) else p' c) = 0 := by simp
      have h2 : ∑ x ∈ Finset.univ.erase c, (if x = c then (0 : ℝ) else p' x) =
          ∑ x ∈ Finset.univ.erase c, p' x :=
        Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_erase.mp hx).1])
      linarith [hp'.2, Finset.add_sum_erase Finset.univ p' (Finset.mem_univ c)]
    rw [hsum_er]
  dsimp only at hkl
  rw [hkl_fun, hZ_eq, hcost_exp] at hkl
  exact ⟨hprob, hpos, by linarith⟩

noncomputable def permTestTargetConst (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) : ℝ :=
  let i : Fin b := ⟨k.1 / (P.lSig + 1),
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩
  let s := k.1 % (P.lSig + 1)
  if mask i then
    if hs : s < P.lSig then log2 (gibbsSigZ P ⟨s, hs⟩)
    else log2 (P.T_tag : ℝ) - (P.B : ℝ)
  else
    if s < P.lSig then (P.kPow : ℝ)
    else log2 (P.T_tag : ℝ)

noncomputable def permTestPairCostTerm (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (_p0 _q0 : stepAlpha P b k → ℝ)
    (κ : stepAlpha P b k × stepAlpha P b k → ℝ) : ℝ :=
  let i : Fin b := ⟨k.1 / (P.lSig + 1),
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩
  let s := k.1 % (P.lSig + 1)
  if mask i then
    if s < P.lSig then
      ((P.aSig s : ℝ) / 2) * ∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
    else
      (P.B : ℝ) * ∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
  else 0

noncomputable def permTestStepSlack (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (p0 q0 : stepAlpha P b k → ℝ)
    (κ : stepAlpha P b k × stepAlpha P b k → ℝ) : ℝ :=
  permTestTargetConst P b mask k - (shannonEntropy p0 + shannonEntropy q0) / 2 +
    permTestPairCostTerm P b mask k p0 q0 κ

private lemma permTestTargetConst_sum (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool) :
    (∑ k : Fin (b * (P.lSig + 1)), permTestTargetConst P b mask k) =
      (b : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
        ∑ i : Fin b, if mask i then permTestCmain P else 0 := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_eq : log2 (P.M0 : ℝ) =
      (4 + (P.lSig : ℝ)) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) := by
    have h1 : (P.M0 : ℝ) = (2 : ℝ) ^ ((4 + P.lSig) * P.kPow) * (P.T_tag : ℝ) := by
      unfold CompilerParams.M0 CompilerParams.q
      push_cast
      rw [← pow_mul, mul_comm P.kPow]
    have h2 : log2 ((2 : ℝ) ^ ((4 + P.lSig) * P.kPow)) = ((4 + P.lSig) * P.kPow : ℕ) := by
      simpa using log2_two_pow ((4 + P.lSig) * P.kPow)
    rw [h1, log2_mul_pos (by positivity) (Nat.cast_pos.mpr P.T_tag_pos)]
    push_cast at h2 ⊢
    rw [h2]
  have hsig_Z := permTest_gibbs_sig_prop P
  have hCm_eq : permTestCmain P =
      (P.B : ℝ) + (P.lSig : ℝ) * (P.kPow : ℝ) - ∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ) := by
    unfold permTestCmain permTestCs
    linarith [hsig_Z.2.2]
  rw [← Equiv.sum_comp (prodStepEquiv P b), Fintype.sum_prod_type]
  have hrow : ∀ i : Fin b, (∑ s : Fin (P.lSig + 1),
      permTestTargetConst P b mask (prodStepEquiv P b (i, s))) =
      (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) - if mask i then permTestCmain P else 0 := by
    intro i
    have hk_div : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b (i, s)).1 / (P.lSig + 1) = i.1 :=
      fun s => by
        dsimp [prodStepEquiv]
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
          Nat.div_eq_of_lt s.2, zero_add]
    have hk_mod : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b (i, s)).1 % (P.lSig + 1) = s.1 :=
      fun s => by
        dsimp [prodStepEquiv]
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    rw [Fin.sum_univ_castSucc]
    have hlast_nlt : ¬ (prodStepEquiv P b (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
      rw [hk_mod]; simp
    by_cases hm : mask i = true
    · have hi_eq : ∀ s : Fin (P.lSig + 1), (⟨(prodStepEquiv P b (i, s)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (prodStepEquiv P b (i, s)).2
            (Nat.mul_comm b (P.lSig + 1)))⟩ : Fin b) =
          i := fun s => by ext; exact hk_div s
      have hsig_part : ∑ s : Fin P.lSig, permTestTargetConst P b mask
          (prodStepEquiv P b (i, s.castSucc)) = ∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have hs_lt : (prodStepEquiv P b (i, s.castSucc)).1 % (P.lSig + 1) < P.lSig := by
          rw [hk_mod]; exact s.2
        unfold permTestTargetConst
        rw [hi_eq s.castSucc]
        simp only [hm, ↓reduceIte, ↓reduceDIte, hs_lt]
        congr 2; ext; exact hk_mod s.castSucc
      have htag_part : permTestTargetConst P b mask (prodStepEquiv P b (i, Fin.last P.lSig)) =
          log2 (P.T_tag : ℝ) - (P.B : ℝ) := by
        unfold permTestTargetConst
        rw [hi_eq (Fin.last P.lSig)]
        simp only [hm, ↓reduceIte, ↓reduceDIte, hlast_nlt]
      rw [hsig_part, htag_part, hm]
      simp only [↓reduceIte]
      linarith [hM0_eq, hCm_eq]
    · have hm_f : mask i = false := Bool.eq_false_iff.mpr hm
      have hi_eq : ∀ s : Fin (P.lSig + 1), (⟨(prodStepEquiv P b (i, s)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (prodStepEquiv P b (i, s)).2
            (Nat.mul_comm b (P.lSig + 1)))⟩ : Fin b) =
          i := fun s => by ext; exact hk_div s
      have hsig_part : ∑ s : Fin P.lSig, permTestTargetConst P b mask
          (prodStepEquiv P b (i, s.castSucc)) = (P.lSig : ℝ) * (P.kPow : ℝ) := by
        have hpt : ∀ s : Fin P.lSig, permTestTargetConst P b mask
            (prodStepEquiv P b (i, s.castSucc)) = (P.kPow : ℝ) := fun s => by
          have hs_lt : (prodStepEquiv P b (i, s.castSucc)).1 % (P.lSig + 1) < P.lSig := by
            rw [hk_mod]; exact s.2
          unfold permTestTargetConst
          rw [hi_eq s.castSucc]
          simp only [hm_f, Bool.false_eq_true, ↓reduceIte, hs_lt]
        rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      have htag_part : permTestTargetConst P b mask (prodStepEquiv P b (i, Fin.last P.lSig)) =
          log2 (P.T_tag : ℝ) := by
        unfold permTestTargetConst
        rw [hi_eq (Fin.last P.lSig)]
        simp only [hm_f, Bool.false_eq_true, ↓reduceIte, hlast_nlt]
      rw [hsig_part, htag_part, hm_f]
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      linarith [hM0_eq]
  rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]

private lemma permTest_kl_uniform_eq {T_tag : ℕ} (hT : 0 < T_tag) {p' : Fin T_tag → ℝ}
    (hp' : IsProbDist p') :
    log2 (T_tag : ℝ) - shannonEntropy p' = klDiv p' (fun _ => 1 / (T_tag : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T_tag : ℝ) := Nat.cast_pos.mpr hT
  unfold klDiv shannonEntropy
  have hpt : ∀ t : Fin T_tag,
      (if p' t = 0 then (0 : ℝ) else p' t * log2 (p' t / (1 / (T_tag : ℝ)))) =
      (if p' t = 0 then 0 else p' t * log2 (p' t)) + p' t * log2 (T_tag : ℝ) := by
    intro t
    by_cases ht : p' t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      have ht_pos : 0 < p' t := lt_of_le_of_ne (hp'.1 t) (Ne.symm ht)
      rw [one_div (T_tag : ℝ), div_inv_eq_mul, log2_mul_pos ht_pos hT_pos]
      ring
  rw [Finset.sum_congr rfl (fun t _ => hpt t), Finset.sum_add_distrib, ← Finset.sum_mul, hp'.2,
    one_mul]
  ring

lemma permTestStepSlack_lower_props (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (p0 q0 : stepAlpha P b k → ℝ)
    (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let i : Fin b := ⟨k.1 / (P.lSig + 1),
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩
    let s := k.1 % (P.lSig + 1)
    let κ := permTestStepOp P b mask k p0 q0
    0 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
    (mask i = true → ∀ hs : s < P.lSig,
      let e := stepAlphaEquivSig P b hs
      let p' : Fin P.q → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.q → ℝ := fun x => q0 (e.symm x)
      let ℓ : Fin P.lSig := ⟨s, hs⟩
      (∀ c : Fin P.q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c →
        (1 / 2 : ℝ) * klDiv p' (gibbsSigCenterProb P ℓ c) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((∀ c : Fin P.q, ¬ (3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c)) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ)) ∧
    (mask i = true → ∀ hns : ¬ s < P.lSig,
      let e := stepAlphaEquivTag P b hns
      let p' : Fin P.T_tag → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.T_tag → ℝ := fun x => q0 (e.symm x)
      (((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4)) →
        (1 / 2 : ℝ) * klDiv p' (fun _ => 1 / (P.T_tag : ℝ)) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((¬ ((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4))) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ)) ∧
    (mask i = false →
      (∀ hs : s < P.lSig,
        ((P.kPow : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ (P.kPow : ℝ) - shannonEntropy p0) ∧
      (∀ _hns : ¬ s < P.lSig,
        (log2 (P.T_tag : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ log2 (P.T_tag : ℝ) - shannonEntropy p0)) := by
  intro i s κ
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hT_pos : 0 < P.T_tag := P.T_tag_pos
  have hlogq : log2 (P.q : ℝ) = (P.kPow : ℝ) := by
    unfold CompilerParams.q
    exact log2_two_pow P.kPow
  have hlogT : log2 (P.T_tag : ℝ) = 16 * ((P.B : ℝ) + 1) := by
    unfold CompilerParams.T_tag
    rw [log2_two_pow]
    push_cast; rfl
  have hs_active_fn : mask i = true → ∀ hs : s < P.lSig,
      let e := stepAlphaEquivSig P b hs
      let p' : Fin P.q → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.q → ℝ := fun x => q0 (e.symm x)
      let ℓ : Fin P.lSig := ⟨s, hs⟩
      (∀ c : Fin P.q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c →
        (1 / 2 : ℝ) * klDiv p' (gibbsSigCenterProb P ℓ c) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((∀ c : Fin P.q, ¬ (3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c)) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ) := by
    intro hm hs e p' q' ℓ
    have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
    have hq' : IsProbDist q' := ⟨fun _ => hq0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hq0.2⟩
    have hHp : shannonEntropy p' = shannonEntropy p0 := shannonEntropy_equiv_invariant e.symm p0
    have hHq : shannonEntropy q' = shannonEntropy q0 := shannonEntropy_equiv_invariant e.symm q0
    have hκ_eq : κ = fun ab => sigCouplingFn P.q p' q' (e ab.1, e ab.2) := by
      ext ab
      have hm_val : mask ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩ =
          true := hm
      have hs_val : k.1 % (P.lSig + 1) < P.lSig := hs
      dsimp only [κ, permTestStepOp]
      simp only [hm_val, hs_val, ↓reduceIte, ↓reduceDIte]
      rfl
    have hdis_eq : (∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
        ∑ xy : Fin P.q × Fin P.q,
          sigCouplingFn P.q p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      rw [hκ_eq]
      exact Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun ab => by
        change sigCouplingFn P.q p' q' (e ab.1, e ab.2) * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0) =
          sigCouplingFn P.q p' q' (e ab.1, e ab.2) * (if e ab.1 ≠ e ab.2 then (1 : ℝ) else 0)
        by_cases hab : ab.1 = ab.2
        · have he : e ab.1 = e ab.2 := congrArg e hab
          simp only [hab, he, ne_eq, not_true_eq_false, ↓reduceIte]
        · have he : e ab.1 ≠ e ab.2 := fun h => hab (e.injective h)
          simp only [hab, he, ne_eq, not_false_eq_true, ↓reduceIte])
    have hslack_eq : permTestStepSlack P b mask k p0 q0 κ =
        log2 (gibbsSigZ P ℓ) - (shannonEntropy p' + shannonEntropy q') / 2 +
        ((P.aSig s : ℝ) / 2) * ∑ xy : Fin P.q × Fin P.q,
          sigCouplingFn P.q p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
      change (if mask i then if hs' : s < P.lSig then _ else _ else _) -
          (shannonEntropy p0 + shannonEntropy q0) / 2 +
          (if mask i then if s < P.lSig then _ else _ else _) = _
      simp only [hm, hs, ↓reduceIte, ↓reduceDIte]
      dsimp only [ℓ]
      rw [hHp, hHq, hdis_eq]
    constructor
    · intro c hc
      have hhex : ∃ c0 : Fin P.q, 3 / 4 ≤ p' c0 ∧ 3 / 4 ≤ q' c0 := ⟨c, hc⟩
      have hcond : IsProbDist p' ∧ IsProbDist q' ∧
          ∃ c0 : Fin P.q, 3 / 4 ≤ p' c0 ∧ 3 / 4 ≤ q' c0 := ⟨hp', hq', hhex⟩
      have hc0_eq : Classical.choose hcond.2.2 = c := by
        have hc0 := Classical.choose_spec hcond.2.2
        by_contra hne
        have hsum : p' (Classical.choose hcond.2.2) + p' c ≤ 1 := by
          have htot := hp'.2
          rw [← Finset.add_sum_erase Finset.univ p' (Finset.mem_univ c)] at htot
          have hle := Finset.single_le_sum (fun x _ => hp'.1 x)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          linarith
        linarith [hc0.1, hc.1]
      have hsig_eq : sigCouplingFn P.q p' q' = antiCenterCoupling c p' q' := by
        unfold sigCouplingFn; rw [dite_eq_left_of_eq_true (eq_true hcond), hc0_eq]
      have hprop := antiCenterCoupling_prop c hp' hq' hc.1 hc.2 (fun _ => 0) (fun _ => 0)
      rw [hslack_eq, hsig_eq, hprop.2.2.2.1]
      have hkl1 := gibbsSigCenterProb_prop P ℓ c hp'
      have hkl2 := gibbsSigCenterProb_prop P ℓ c hq'
      have hkl2_nn : 0 ≤ klDiv q' (gibbsSigCenterProb P ℓ c) :=
        klDiv_nonneg hq' hkl2.1 (fun x _ => hkl2.2.1 x)
      have ha_eq : (P.aSig s : ℝ) = (P.aSig ℓ.1 : ℝ) := rfl
      rw [ha_eq]
      linarith [hkl1.2.2, hkl2.2.2]
    · intro hno
      have hcond : ¬ (IsProbDist p' ∧ IsProbDist q' ∧
          ∃ c0 : Fin P.q, 3 / 4 ≤ p' c0 ∧ 3 / 4 ≤ q' c0) := fun h =>
        let ⟨c, hc⟩ := h.2.2; hno c hc
      have hsig_eq : sigCouplingFn P.q p' q' = fun xy => p' xy.1 * q' xy.2 := by
        unfold sigCouplingFn; rw [dite_eq_right_of_eq_false (eq_false hcond)]
      have hdis_ge : 1 / 4 ≤ ∑ xy : Fin P.q × Fin P.q,
          (p' xy.1 * q' xy.2) * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
        have htot : (∑ xy : Fin P.q × Fin P.q, p' xy.1 * q' xy.2) =
            (∑ xy : Fin P.q × Fin P.q, (p' xy.1 * q' xy.2) *
              (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) +
            ∑ xy : Fin P.q × Fin P.q, (p' xy.1 * q' xy.2) *
              (if xy.1 = xy.2 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
        have hind := (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).1.2
        have hdiag : ∑ xy : Fin P.q × Fin P.q, (p' xy.1 * q' xy.2) *
            (if xy.1 = xy.2 then (1 : ℝ) else 0) = ∑ x : Fin P.q, p' x * q' x := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro hk; exact (hk (Finset.mem_univ _)).elim)
        have hno_le := no_common_center_indep_disagree hp' hq' hno
        linarith
      have hHp_le : shannonEntropy p' ≤ (P.kPow : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hq_pos⟩⟩ _ hp'
        rw [Fintype.card_fin, hlogq] at h; exact h
      have hHq_le : shannonEntropy q' ≤ (P.kPow : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hq_pos⟩⟩ _ hq'
        rw [Fintype.card_fin, hlogq] at h; exact h
      have hZ_ge1 : 0 ≤ log2 (gibbsSigZ P ℓ) := by
        refine log2_nonneg ?_
        unfold gibbsSigZ gibbsSigCost
        have h1 : (2 : ℝ) ^ (-(if (⟨0, hq_pos⟩ : Fin P.q).1 = 0 then (0 : ℝ) else
            (P.aSig ℓ.1 : ℝ))) = 1 := by simp
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin P.q)), h1]
        have hnn : 0 ≤ ∑ e ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin P.q),
            (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
      have ha_big : (P.kPow : ℝ) + 1 ≤ (P.aSig s : ℝ) / 8 := by
        have h1 : P.kPow ≤ P.q := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
        have h2 : 32 ≤ P.q := P.q_ge_32
        have h3 : 1 ≤ CompilerParams.wSig s := by
          unfold CompilerParams.wSig; exact Nat.one_le_two_pow
        have h4 : P.aSig s = 64 * P.q * CompilerParams.wSig s := rfl
        have h5 : 64 * P.q ≤ P.aSig s := by rw [h4]; exact Nat.le_mul_of_pos_right _ h3
        have h1R : (P.kPow : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast h1
        have h2R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast h2
        have h5R : 64 * (P.q : ℝ) ≤ (P.aSig s : ℝ) := by exact_mod_cast h5
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdis_ge (by positivity : (0 : ℝ) ≤ (P.aSig s : ℝ) / 2)
      rw [hslack_eq, hsig_eq]
      linarith
  have ht_active_fn : mask i = true → ∀ hns : ¬ s < P.lSig,
      let e := stepAlphaEquivTag P b hns
      let p' : Fin P.T_tag → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.T_tag → ℝ := fun x => q0 (e.symm x)
      (((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4)) →
        (1 / 2 : ℝ) * klDiv p' (fun _ => 1 / (P.T_tag : ℝ)) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((¬ ((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4))) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ) := by
    intro hm hns e p' q'
    have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
    have hq' : IsProbDist q' := ⟨fun _ => hq0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hq0.2⟩
    have hHp : shannonEntropy p' = shannonEntropy p0 := shannonEntropy_equiv_invariant e.symm p0
    have hHq : shannonEntropy q' = shannonEntropy q0 := shannonEntropy_equiv_invariant e.symm q0
    have hκ_eq : κ = fun ab => tagCouplingFn P.T_tag p' q' (e ab.1, e ab.2) := by
      ext ab
      have hm_val : mask ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b (P.lSig + 1)))⟩ =
          true := hm
      have hns_val : ¬ k.1 % (P.lSig + 1) < P.lSig := hns
      dsimp only [κ, permTestStepOp]
      simp only [hm_val, hns_val, ↓reduceIte, ↓reduceDIte]
      rfl
    have hdis_eq : (∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
        ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      rw [hκ_eq]
      exact Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun ab => by
        change tagCouplingFn P.T_tag p' q' (e ab.1, e ab.2) *
            (if ab.1 ≠ ab.2 then (1 : ℝ) else 0) =
          tagCouplingFn P.T_tag p' q' (e ab.1, e ab.2) *
            (if e ab.1 ≠ e ab.2 then (1 : ℝ) else 0)
        by_cases hab : ab.1 = ab.2
        · have he : e ab.1 = e ab.2 := congrArg e hab
          simp only [hab, he, ne_eq, not_true_eq_false, ↓reduceIte]
        · have he : e ab.1 ≠ e ab.2 := fun h => hab (e.injective h)
          simp only [hab, he, ne_eq, not_false_eq_true, ↓reduceIte])
    have hslack_eq : permTestStepSlack P b mask k p0 q0 κ =
        log2 (P.T_tag : ℝ) - (P.B : ℝ) - (shannonEntropy p' + shannonEntropy q') / 2 +
        (P.B : ℝ) * ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
      change (if mask i then if hs' : s < P.lSig then _ else _ else _) -
          (shannonEntropy p0 + shannonEntropy q0) / 2 +
          (if mask i then if s < P.lSig then _ else _ else _) = _
      simp only [hm, ↓reduceIte, ↓reduceDIte, hns]
      rw [hHp, hHq, hdis_eq]
    constructor
    · intro hmax
      have hcond : IsProbDist p' ∧ IsProbDist q' ∧
          (∀ t : Fin P.T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin P.T_tag, q' t ≤ 1 / 4) :=
        ⟨hp', hq', hmax.1, hmax.2⟩
      have hspec := Classical.choose_spec (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1
        hcond.2.2.2)
      have htag_eq : tagCouplingFn P.T_tag p' q' =
          Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2) := by
        unfold tagCouplingFn; rw [dite_eq_left_of_eq_true (eq_true hcond)]
      have hdis1 : (∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) = 1 := by
        rw [htag_eq]
        have htot : (∑ xy : Fin P.T_tag × Fin P.T_tag,
            Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2) xy) =
            (∑ xy, Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1
              hcond.2.2.2) xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) +
            ∑ xy, Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1
              hcond.2.2.2) xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
        have hdiag0 : ∑ xy : Fin P.T_tag × Fin P.T_tag,
            Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2) xy *
              (if xy.1 = xy.2 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun xy _ => by
            by_cases h : xy.1 = xy.2
            · have hxy : xy = (xy.2, xy.2) := Prod.ext h rfl
              rw [hxy, hspec.2.2.2.1 xy.2, zero_mul]
            · simp [h])
        rw [hspec.1.2, hdiag0, add_zero] at htot
        exact htot.symm
      rw [hslack_eq, hdis1, mul_one]
      have hkl_p := permTest_kl_uniform_eq hT_pos hp'
      have hkl_q := permTest_kl_uniform_eq hT_pos hq'
      have hkl_q_nn : 0 ≤ klDiv q' (fun _ => 1 / (P.T_tag : ℝ)) :=
        klDiv_nonneg hq' ⟨fun _ => by positivity, by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
            mul_inv_cancel₀ (Nat.cast_pos.mpr hT_pos).ne']⟩ (fun _ _ => by positivity)
      linarith
    · intro hnot
      have hcond : ¬ (IsProbDist p' ∧ IsProbDist q' ∧
          (∀ t : Fin P.T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin P.T_tag, q' t ≤ 1 / 4)) := fun h =>
        hnot ⟨h.2.2.1, h.2.2.2⟩
      have htag_eq : tagCouplingFn P.T_tag p' q' = fun xy => p' xy.1 * q' xy.2 := by
        unfold tagCouplingFn; rw [dite_eq_right_of_eq_false (eq_false hcond)]
      have hdis_nn : 0 ≤ ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
        rw [htag_eq]
        exact Finset.sum_nonneg (fun xy _ =>
          mul_nonneg (mul_nonneg (hp'.1 _) (hq'.1 _)) (by split_ifs <;> norm_num))
      have hHp_le : shannonEntropy p' ≤ log2 (P.T_tag : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hT_pos⟩⟩ _ hp'
        rw [Fintype.card_fin] at h; exact h
      have hHq_le : shannonEntropy q' ≤ log2 (P.T_tag : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hT_pos⟩⟩ _ hq'
        rw [Fintype.card_fin] at h; exact h
      have hlogT_nn : 0 ≤ log2 (P.T_tag : ℝ) := by rw [hlogT]; positivity
      have hsmall : shannonEntropy p' + shannonEntropy q' ≤
          1 + (7 / 4 : ℝ) * log2 (P.T_tag : ℝ) := by
        have hsplit : (∃ t0, 1 / 4 < p' t0) ∨ (∃ t0, 1 / 4 < q' t0) := by
          by_contra hnone
          push Not at hnone
          exact hnot ⟨hnone.1, hnone.2⟩
        rcases hsplit with ⟨t0, ht0⟩ | ⟨t0, ht0⟩
        · have hs := @entropy_split_subset_le _ _ ⟨t0⟩ _ hp' {t0}
          simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, log2_one,
            mul_zero, add_zero, Fintype.card_fin] at hs
          have h1m : 1 - p' t0 ≤ 3 / 4 := by linarith
          have hm := mul_le_mul_of_nonneg_right h1m hlogT_nn
          linarith
        · have hs := @entropy_split_subset_le _ _ ⟨t0⟩ _ hq' {t0}
          simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, log2_one,
            mul_zero, add_zero, Fintype.card_fin] at hs
          have h1m : 1 - q' t0 ≤ 3 / 4 := by linarith
          have hm := mul_le_mul_of_nonneg_right h1m hlogT_nn
          linarith
      have hB_ge : (100 : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast P.B_pos
      have hmul_nn : 0 ≤ (P.B : ℝ) * ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) :=
        mul_nonneg (Nat.cast_nonneg _) hdis_nn
      rw [hslack_eq]
      linarith [hlogT]
  have hpass_fn : mask i = false →
      (∀ hs : s < P.lSig,
        ((P.kPow : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ (P.kPow : ℝ) - shannonEntropy p0) ∧
      (∀ hns : ¬ s < P.lSig,
        (log2 (P.T_tag : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ log2 (P.T_tag : ℝ) - shannonEntropy p0) := by
    intro hm
    constructor
    · intro hs
      let e := stepAlphaEquivSig P b hs
      have hcard : Fintype.card (stepAlpha P b k) = P.q :=
        (Fintype.card_congr e).trans (Fintype.card_fin P.q)
      have hp_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hq_pos⟩⟩ _ hp0
      have hq_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hq_pos⟩⟩ _ hq0
      rw [hcard, hlogq] at hp_le hq_le
      have hslack : permTestStepSlack P b mask k p0 q0 κ =
          (P.kPow : ℝ) - (shannonEntropy p0 + shannonEntropy q0) / 2 := by
        unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
        change (if mask i then _ else if s < P.lSig then _ else _) -
            (shannonEntropy p0 + shannonEntropy q0) / 2 +
            (if mask i then _ else 0) = _
        rw [eq_true hs]
        simp only [hm, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hslack]
      exact ⟨by linarith, by linarith⟩
    · intro hns
      let e := stepAlphaEquivTag P b hns
      have hcard : Fintype.card (stepAlpha P b k) = P.T_tag :=
        (Fintype.card_congr e).trans (Fintype.card_fin P.T_tag)
      have hp_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hT_pos⟩⟩ _ hp0
      have hq_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hT_pos⟩⟩ _ hq0
      rw [hcard] at hp_le hq_le
      have hslack : permTestStepSlack P b mask k p0 q0 κ =
          log2 (P.T_tag : ℝ) - (shannonEntropy p0 + shannonEntropy q0) / 2 := by
        unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
        change (if mask i then _ else if s < P.lSig then _ else _) -
            (shannonEntropy p0 + shannonEntropy q0) / 2 +
            (if mask i then _ else 0) = _
        rw [eq_false hns]
        simp only [hm, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hslack]
      exact ⟨by linarith, by linarith⟩
  have hnn : 0 ≤ permTestStepSlack P b mask k p0 q0 κ := by
    by_cases hm : mask i = true
    · by_cases hs : s < P.lSig
      · let e := stepAlphaEquivSig P b hs
        let p' : Fin P.q → ℝ := fun x => p0 (e.symm x)
        let q' : Fin P.q → ℝ := fun x => q0 (e.symm x)
        have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
          (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
        by_cases hex : ∃ c : Fin P.q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c
        · obtain ⟨c, hc⟩ := hex
          have h1 := (hs_active_fn hm hs).1 c hc
          have hkl := gibbsSigCenterProb_prop P ⟨s, hs⟩ c hp'
          have hkl_nn := klDiv_nonneg hp' hkl.1 (fun x _ => hkl.2.1 x)
          linarith
        · linarith [(hs_active_fn hm hs).2 (not_exists.mp hex)]
      · let e := stepAlphaEquivTag P b hs
        let p' : Fin P.T_tag → ℝ := fun x => p0 (e.symm x)
        let q' : Fin P.T_tag → ℝ := fun x => q0 (e.symm x)
        have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
          (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
        by_cases hmax : (∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4)
        · have h1 := (ht_active_fn hm hs).1 hmax
          have hkl_nn : 0 ≤ klDiv p' (fun _ => 1 / (P.T_tag : ℝ)) :=
            klDiv_nonneg hp' ⟨fun _ => by positivity, by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
                mul_inv_cancel₀ (Nat.cast_pos.mpr hT_pos).ne']⟩ (fun _ _ => by positivity)
          linarith
        · linarith [(ht_active_fn hm hs).2 hmax]
    · have hm_f : mask i = false := Bool.eq_false_iff.mpr hm
      by_cases hs : s < P.lSig
      · have h1 := (hpass_fn hm_f).1 hs; linarith
      · have h1 := (hpass_fn hm_f).2 hs; linarith
  exact ⟨hnn, hs_active_fn, ht_active_fn, hpass_fn⟩

structure Eq62Witness (T : PermTest) (D r0 rt : ℚ) (b : ℕ+) (ι : Type*) [Fintype ι] where
  P : CompilerParams
  w : ι → ℝ
  hw : IsProbDist w
  px : ι → Word P.M0 b.1 → ℝ
  hpx : ∀ z, IsProbDist (px z)
  pRaw : ι → (Fin b.1 → Fin 4 → Fin P.q) → ℝ
  hpRaw : ∀ z, IsProbDist (pRaw z)
  pFib : ι → (Fin b.1 → Fin 4 → Fin P.q) →
    (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ
  hpFib : ∀ z R, IsProbDist (pFib z R)
  S_mask : ι → (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool
  gammaCorr : ι → ℝ
  hgammaCorr : ∀ z, 0 ≤ gammaCorr z
  gammaBuf : ι → ℝ
  hgammaBuf : ∀ z, 0 ≤ gammaBuf z
  thetaDiffExp : ι → (Fin b.1 → Fin 4 → Fin P.q) → ℝ
  hthetaDiffExp : ∀ z R, 0 ≤ thetaDiffExp z R
  thetaModeDist : ι → (Fin b.1 → Fin 4 → Fin P.q) → ℝ
  hthetaMode_le : ∀ z R, thetaModeDist z R ≤ 4 * thetaDiffExp z R
  s_tot : ℝ
  hs_nn : 0 ≤ s_tot
  h_main_eq62 :
    (∑ z : ι, w z * (gammaCorr z + gammaBuf z)) +
    (∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z))) +
    (∑ z : ι, w z * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
      (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
        (permTestStepSlack P b.1 (S_mask z R)) + thetaDiffExp z R)) ≤ s_tot
  h_rawDeficit_nn : ∀ z, 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z)
  h_stepSlack_nn : ∀ z R, 0 ≤ expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
    (permTestStepSlack P b.1 (S_mask z R))
  h_px_decomp : ∀ z x, px z x = pRaw z (rawFiberEquiv P b.1 x).1 *
    pFib z (rawFiberEquiv P b.1 x).1 (rawFiberEquiv P b.1 x).2
  h_S_mask_def : ∀ z R i,
    (S_mask z R i = true → 1 / 2 ≤ ∑ y, pFib z R y *
      (if permTestTheta P (fun _ => 0) = 1 then 1 else 0)) ∨ True

lemma permTest_eq_6_2 (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hμ : ∀ z, IsProbDist (μ z))
    (l : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hl : ∀ z, IsUpperVector (permTestToLossTable T D r0 rt) b (l z))
    {D_lim K_bound : ℝ} (hK_pos : 0 < K_bound)
    (h_cost : ∑ z : ι, w z *
      ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ z u * l z u ≤ (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let P := compilerParamsOf T D r0 rt
    let s_tot : ℝ := log2 K_bound - (b.1 : ℝ) * (rt : ℝ) +
      (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ))
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let eRF := rawFiberEquiv P b.1
    let pRaw : ι → (Fin b.1 → Fin 4 → Fin P.q) → ℝ := fun z =>
      margLeft (fun Ry => px z (eRF.symm Ry))
    let pFib : ι → (Fin b.1 → Fin 4 → Fin P.q) →
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun z R y =>
      if pRaw z R = 0 then (if y = stepAlphaInhab P b.1 then 1 else 0)
      else condProb (fun Ry => px z (eRF.symm Ry)) R y
    let S_mask : ι → (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool := fun z R i =>
      decide (1 / 2 ≤ ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib z R y * permTestTheta P (pbuf z (eRF.symm (R, y)) i))
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (0 ≤ s_tot) ∧
    (∀ z, 0 ≤ gammaCorr z ∧ 0 ≤ gammaBuf z) ∧
    (∀ z, 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z)) ∧
    (∀ z R, 0 ≤ expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
      (permTestStepSlack P b.1 (S_mask z R))) ∧
    (∑ z : ι, w z * (gammaCorr z + gammaBuf z)) +
    (∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z))) +
    (∑ z : ι, w z * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
      (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
        (permTestStepSlack P b.1 (S_mask z R)) +
       (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
         pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
           (if S_mask z R i then (1 : ℝ) else 0)|)) ≤ s_tot := by
  intro P s_tot eMB px pbuf eRF pRaw pFib S_mask gammaCorr gammaBuf
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hjoint : ∀ z : ι, IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 =>
      μ z (eMB.symm xy)) := fun z => ⟨fun _ => (hμ z).1 _,
    (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans (hμ z).2⟩
  have hpx_prob : ∀ z : ι, IsProbDist (px z) := fun z => margLeft_isProbDist (hjoint z)
  have hpx_rf : ∀ z : ι, IsProbDist (fun Ry : (Fin b.1 → Fin 4 → Fin P.q) ×
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) => px z (eRF.symm Ry)) := fun z =>
    ⟨fun _ => (hpx_prob z).1 _,
      (Fintype.sum_equiv eRF.symm _ _ (fun _ => rfl)).trans (hpx_prob z).2⟩
  have hpRaw_prob : ∀ z : ι, IsProbDist (pRaw z) := fun z => margLeft_isProbDist (hpx_rf z)
  have hpFib_prob : ∀ z R, IsProbDist (pFib z R) := fun z R => by
    by_cases hR : pRaw z R = 0
    · simp only [pFib, hR, ↓reduceIte]; exact isProbDist_dirac_step _
    · simp only [pFib, hR, ↓reduceIte]; exact condProb_isProbDist (hpx_rf z) hR
  -- Define two-copy coupling `γ z R`
  let γ : ι → (Fin b.1 → Fin 4 → Fin P.q) →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ) := fun z R =>
    buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
  have hγ_prop : ∀ z R, IsProbDist (γ z R) ∧ margLeft (γ z R) = pFib z R ∧
      margRight (γ z R) = pFib z R ∧
      IsStepBoundedCorrCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (3 / 4 : ℝ) (γ z R) :=
    fun z R => buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
      (by norm_num) (permTestStepOp P b.1 (S_mask z R))
      (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)
  let κ_type : ι → Type := fun _ =>
    (Fin b.1 → Fin 4 → Fin P.q) ×
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k))
  have hκ_ne : ∀ z, Nonempty (κ_type z) := fun _ =>
    ⟨(fun _ _ => ⟨0, hq_pos⟩, stepAlphaInhab P b.1, stepAlphaInhab P b.1)⟩
  let lam : ∀ z, κ_type z → ℝ := fun z α => pRaw z α.1 * γ z α.1 α.2
  have hlam : ∀ z, IsProbDist (lam z) := fun z => ⟨fun α => mul_nonneg ((hpRaw_prob z).1 _)
    ((hγ_prop z α.1).1.1 _), by
    dsimp [lam]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hγ_prop z _).1.2, mul_one]
    exact (hpRaw_prob z).2⟩
  let nu : ∀ z, κ_type z → Word P.M0 b.1 → ℝ := fun _ α x =>
    (1 / 2 : ℝ) * (if x = eRF.symm (α.1, α.2.1) then 1 else 0) +
    (1 / 2 : ℝ) * (if x = eRF.symm (α.1, α.2.2) then 1 else 0)
  have hnu : ∀ z α, IsProbDist (nu z α) := fun z α => ⟨fun x => by
    dsimp [nu]; split_ifs <;> norm_num, by
    dsimp [nu]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; norm_num⟩
  have hmean : ∀ z x, ∑ α : κ_type z, lam z α * nu z α x = px z x := by
    intro z x
    let R0 := (eRF x).1
    let y0 := (eRF x).2
    have hpt : ∀ α : κ_type z, lam z α * nu z α x =
        (1 / 2 : ℝ) * (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) +
        (1 / 2 : ℝ) * (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) := by
      intro α
      have h1 : (x = eRF.symm (α.1, α.2.1)) ↔ (α.1 = R0 ∧ α.2.1 = y0) := by
        rw [eRF.eq_symm_apply]
        exact ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
          fun h => Prod.ext h.1.symm h.2.symm⟩
      have h2 : (x = eRF.symm (α.1, α.2.2)) ↔ (α.1 = R0 ∧ α.2.2 = y0) := by
        rw [eRF.eq_symm_apply]
        exact ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
          fun h => Prod.ext h.1.symm h.2.symm⟩
      dsimp [lam, nu]
      by_cases ha1 : α.1 = R0 ∧ α.2.1 = y0 <;> by_cases ha2 : α.1 = R0 ∧ α.2.2 = y0
      · have h1' : x = eRF.symm (α.1, α.2.1) := h1.mpr ha1
        have h2' : x = eRF.symm (α.1, α.2.2) := h2.mpr ha2
        have hpair : α.2 = (y0, y0) := Prod.ext ha1.2 ha2.2
        rw [show (if x = eRF.symm (α.1, α.2.1) then (1 : ℝ) else 0) = 1 from by
          simp only [h1', ↓reduceIte]]
        rw [show (if x = eRF.symm (α.1, α.2.2) then (1 : ℝ) else 0) = 1 from by
          simp only [h2', ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) =
          pRaw z R0 * γ z R0 (y0, α.2.2) from by simp only [eq_true ha1, ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) =
          pRaw z R0 * γ z R0 (α.2.1, y0) from by simp only [eq_true ha2, ↓reduceIte]]
        rw [ha1.1, hpair]; ring
      · have h1' : x = eRF.symm (α.1, α.2.1) := h1.mpr ha1
        have h2' : x ≠ eRF.symm (α.1, α.2.2) := fun hh => ha2 (h2.mp hh)
        have hpair : α.2 = (y0, α.2.2) := Prod.ext ha1.2 rfl
        rw [show (if x = eRF.symm (α.1, α.2.1) then (1 : ℝ) else 0) = 1 from by
          simp only [h1', ↓reduceIte]]
        rw [show (if x = eRF.symm (α.1, α.2.2) then (1 : ℝ) else 0) = 0 from by
          simp only [h2', ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) =
          pRaw z R0 * γ z R0 (y0, α.2.2) from by simp only [eq_true ha1, ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) =
          0 from by simp only [ha2, ↓reduceIte]]
        rw [ha1.1, hpair]; ring
      · have h1' : x ≠ eRF.symm (α.1, α.2.1) := fun hh => ha1 (h1.mp hh)
        have h2' : x = eRF.symm (α.1, α.2.2) := h2.mpr ha2
        have hpair : α.2 = (α.2.1, y0) := Prod.ext rfl ha2.2
        rw [show (if x = eRF.symm (α.1, α.2.1) then (1 : ℝ) else 0) = 0 from by
          simp only [h1', ↓reduceIte]]
        rw [show (if x = eRF.symm (α.1, α.2.2) then (1 : ℝ) else 0) = 1 from by
          simp only [h2', ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) =
          0 from by simp only [ha1, ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) =
          pRaw z R0 * γ z R0 (α.2.1, y0) from by simp only [eq_true ha2, ↓reduceIte]]
        rw [ha2.1, hpair]; ring
      · have h1' : x ≠ eRF.symm (α.1, α.2.1) := fun hh => ha1 (h1.mp hh)
        have h2' : x ≠ eRF.symm (α.1, α.2.2) := fun hh => ha2 (h2.mp hh)
        rw [show (if x = eRF.symm (α.1, α.2.1) then (1 : ℝ) else 0) = 0 from by
          simp only [h1', ↓reduceIte]]
        rw [show (if x = eRF.symm (α.1, α.2.2) then (1 : ℝ) else 0) = 0 from by
          simp only [h2', ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) =
          0 from by simp only [ha1, ↓reduceIte]]
        rw [show (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) =
          0 from by simp only [ha2, ↓reduceIte]]
        ring
    rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hs1 : ∑ α : κ_type z,
        (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) =
        pRaw z R0 * pFib z R0 y0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single R0]
      · simp only [eq_self, true_and, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single y0]
        · simp only [eq_self, ↓reduceIte]
          rw [← Finset.mul_sum]
          congr 1
          have := congrFun (hγ_prop z R0).2.1 y0
          exact this
        · intro y _ hy; simp [hy]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro R _ hR; simp [hR]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hs2 : ∑ α : κ_type z,
        (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) =
        pRaw z R0 * pFib z R0 y0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single R0]
      · simp only [eq_self, true_and, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single y0]
        · simp only [eq_self, ↓reduceIte]
          rw [← Finset.mul_sum]
          congr 1
          have := congrFun (hγ_prop z R0).2.2.1 y0
          exact this
        · intro y _ hy; simp [hy]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro R _ hR; simp [hR]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hpx_val : pRaw z R0 * pFib z R0 y0 = px z x := by
      by_cases hR0 : pRaw z R0 = 0
      · have h0 : px z x = 0 := by
          have hmem := Finset.single_le_sum (fun y _ => (hpx_prob z).1 (eRF.symm (R0, y)))
            (Finset.mem_univ y0)
          have hsymm : eRF.symm (R0, y0) = x := eRF.symm_apply_apply x
          rw [hsymm] at hmem
          change px z x ≤ pRaw z R0 at hmem
          linarith [(hpx_prob z).1 x]
        rw [hR0, zero_mul, h0]
      · dsimp [pFib, condProb]
        simp only [hR0, ↓reduceIte]
        have heq : (eRF.symm (R0, y0)) = x := eRF.symm_apply_apply x
        change pRaw z R0 * ((if pRaw z R0 = 0 then 0 else px z (eRF.symm (R0, y0)) / pRaw z R0)) =
          px z x
        simp only [hR0, ↓reduceIte, heq]
        field_simp [hR0]
    rw [hs1, hs2, hpx_val]; ring
  have h61_raw := @permTest_eq_6_1_ensemble T D r0 rt hD0 hD1 hr0 hrt1 hrt2 b ι _ ‹Nonempty ι› w hw
    μ hμ l hl κ_type _ hκ_ne lam hlam nu hnu hmean D_lim K_bound hK_pos h_cost h_rate
  have h61 : (∀ z, 0 ≤ gammaCorr z) ∧ (∀ z, 0 ≤ gammaBuf z) ∧
      (∑ z : ι, w z * ((∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
           (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) +
        gammaCorr z + gammaBuf z) ≤
      (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) + s_tot) := by
    refine ⟨h61_raw.1, h61_raw.2.1, ?_⟩
    have h22 := h61_raw.2.2
    rw [add_assoc] at h22
    exact h22
  -- Analyze each `z` inner term
  have hraw_nn : ∀ z, 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z) := by
    intro z
    have hcard : Fintype.card (Fin b.1 → Fin 4 → Fin P.q) = P.q ^ (4 * b.1) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, mul_comm 4 b.1]
    have hle := @shannonEntropy_le_log2_card _ _ ⟨fun _ _ => ⟨0, hq_pos⟩⟩ _ (hpRaw_prob z)
    rw [hcard] at hle
    have hpow : log2 ((P.q ^ (4 * b.1) : ℕ) : ℝ) = (b.1 : ℝ) * 4 * (P.kPow : ℝ) := by
      have : (P.q ^ (4 * b.1) : ℕ) = 2 ^ (4 * b.1 * P.kPow) := by
        unfold CompilerParams.q; rw [← pow_mul, mul_comm P.kPow]
      rw [this, log2_two_pow]
      push_cast; ring
    linarith
  have hslack_nn : ∀ z R, 0 ≤ expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
      (permTestStepSlack P b.1 (S_mask z R)) := by
    intro z R
    have h0 : (0 : ℝ) = expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
        (fun _ _ _ _ => (0 : ℝ)) := by
      rw [expectedStepSum_const _ _ _ _ _ (hpFib_prob z R) (hpFib_prob z R) (by norm_num)
        _ (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)]
      simp only [Finset.sum_const_zero]
    rw [h0]
    exact expectedStepSum_mono _ _ _ _ _ (hpFib_prob z R) (hpFib_prob z R) (by norm_num)
      _ (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0) _ _
      (fun k p0 q0 hp0 hq0 => (permTestStepSlack_lower_props P b.1 (S_mask z R) k p0 q0 hp0 hq0).1)
  have hsingle_z : ∀ z : ι,
      (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z) +
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
           pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
             (if S_mask z R i then (1 : ℝ) else 0)|) ≤
      (∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
           (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) -
      shannonEntropy (px z) + (b.1 : ℝ) * log2 (P.M0 : ℝ) := by
    intro z
    have hH_px : shannonEntropy (px z) = shannonEntropy (pRaw z) +
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R * shannonEntropy (pFib z R) := by
      have hinv := shannonEntropy_equiv_invariant eRF.symm (px z)
      have hch := entropy_chain_rule (hpx_rf z)
      change shannonEntropy (fun Ry => px z (eRF.symm Ry)) = shannonEntropy (px z) at hinv
      rw [hinv] at hch
      have hml_eq : margLeft (fun Ry => px z (eRF.symm Ry)) = pRaw z := rfl
      rw [hml_eq] at hch
      rw [hch]
      congr 1
      refine Finset.sum_congr rfl (fun R _ => ?_)
      by_cases hR : pRaw z R = 0
      · simp [hR]
      · congr 1
        dsimp [pFib]
        simp [hR]
    have hR_bound : ∀ R : Fin b.1 → Fin 4 → Fin P.q,
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
        (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
            (if S_mask z R i then (1 : ℝ) else 0)| ≤
        (∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
            (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          γ z R yy * ∑ i : Fin b.1,
            ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                permTestCmain P) +
             permTestH0 P * min
               (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
               (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)))) -
        shannonEntropy (pFib z R) + (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) := by
      intro R
      -- Step 1: Decompose `expectedStepSum permTestStepSlack`
      have hslack_split : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) =
          ((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
            ∑ i : Fin b.1, if S_mask z R i then permTestCmain P else 0) -
          shannonEntropy (pFib z R) +
          expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
            (permTestPairCostTerm P b.1 (S_mask z R)) := by
        have heq_f : permTestStepSlack P b.1 (S_mask z R) =
            fun k p0 q0 κ => (permTestTargetConst P b.1 (S_mask z R) k -
              (shannonEntropy p0 + shannonEntropy q0) / 2) +
              permTestPairCostTerm P b.1 (S_mask z R) k p0 q0 κ := rfl
        rw [heq_f, expectedStepSum_add, expectedStepSum_sub,
          expectedStepSum_const _ _ _ _ _ (hpFib_prob z R) (hpFib_prob z R) (by norm_num)
            _ (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0),
          permTestTargetConst_sum]
        have hH_avg : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
            (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2) =
            shannonEntropy (pFib z R) := by
          have hl_e := expectedStepSum_entropy_left (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
            (by norm_num) (permTestStepOp P b.1 (S_mask z R))
            (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)
          have hr_e := expectedStepSum_entropy_right (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
            (by norm_num) (permTestStepOp P b.1 (S_mask z R))
            (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)
          have hhalf : ∀ c1 c2 : ∀ (k : Fin (b.1 * (P.lSig + 1))),
              (stepAlpha P b.1 k → ℝ) → (stepAlpha P b.1 k → ℝ) →
              (stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ) → ℝ,
              expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
                (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2) =
              (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R)) c1 +
              expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R)) c2) / 2 := by
            intro c1 c2
            have hadd := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
              (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
              (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2)
              (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2)
            have heq3 : (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2 +
                (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2) =
                fun k p0 q0 κ => c1 k p0 q0 κ + c2 k p0 q0 κ := by
              ext k p0 q0 κ; ring
            rw [heq3, expectedStepSum_add] at hadd
            linarith
          rw [hhalf (fun _ p0 _ _ => shannonEntropy p0) (fun _ _ q0 _ => shannonEntropy q0),
            hl_e, hr_e]
          ring
        rw [hH_avg]
      -- Step 2: Pair cost term ≤ `∑ yy, γ z R yy * ∑ i, if S_mask z R i then mainG ... else 0`
      let stepPairFn : ∀ k : Fin (b.1 * (P.lSig + 1)),
          stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ := fun k ab =>
        let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b.1 (P.lSig + 1)))⟩
        let s := k.1 % (P.lSig + 1)
        if S_mask z R i then
          if s < P.lSig then ((P.aSig s : ℝ) / 2) * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
          else (P.B : ℝ) * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
        else 0
      have hpair_eval : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestPairCostTerm P b.1 (S_mask z R)) =
          ∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
              (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
            γ z R yy * ∑ k : Fin (b.1 * (P.lSig + 1)), stepPairFn k (yy.1 k, yy.2 k) := by
        have hpe : (∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
              (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
                γ z R yy * ∑ k : Fin (b.1 * (P.lSig + 1)), stepPairFn k (yy.1 k, yy.2 k)) =
            expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
              (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
              (fun i _ _ κ => ∑ ab, κ ab * stepPairFn i ab) :=
          expectedStepSum_pair_eval (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
            (by norm_num) (permTestStepOp P b.1 (S_mask z R))
            (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0) stepPairFn
        rw [hpe]
        congr 1
        ext k p0 q0 κ
        unfold permTestPairCostTerm
        dsimp only [stepPairFn]
        set i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm b.1 (P.lSig + 1)))⟩
        change (if S_mask z R i then
            if k.1 % (P.lSig + 1) < P.lSig then
              ((P.aSig (k.1 % (P.lSig + 1)) : ℝ) / 2) *
                ∑ ab : stepAlpha P b.1 k × stepAlpha P b.1 k,
                  κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
            else (P.B : ℝ) * ∑ ab : stepAlpha P b.1 k × stepAlpha P b.1 k,
                κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
          else 0) =
          ∑ ab : stepAlpha P b.1 k × stepAlpha P b.1 k,
            κ ab * (if S_mask z R i then
              if k.1 % (P.lSig + 1) < P.lSig then
                ((P.aSig (k.1 % (P.lSig + 1)) : ℝ) / 2) *
                  (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
              else (P.B : ℝ) * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
            else 0)
        by_cases hm : S_mask z R i = true
        · simp only [hm, ↓reduceIte]
          by_cases hs : k.1 % (P.lSig + 1) < P.lSig
          · simp only [hs, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ab _ => by ring)
          · simp only [hs, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ab _ => by ring)
        · simp only [hm, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      have hpair_pt : ∀ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
          (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          ∑ k : Fin (b.1 * (P.lSig + 1)), stepPairFn k (yy.1 k, yy.2 k) ≤
          ∑ i : Fin b.1, if S_mask z R i then
            mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0)
            else 0 := by
        intro yy
        rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hk_div : ∀ s : Fin (P.lSig + 1),
            (prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1) = i.1 := fun s => by
          dsimp [prodStepEquiv]
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
            Nat.div_eq_of_lt s.2, zero_add]
        have hk_mod : ∀ s : Fin (P.lSig + 1),
            (prodStepEquiv P b.1 (i, s)).1 % (P.lSig + 1) = s.1 := fun s => by
          dsimp [prodStepEquiv]
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        have hi_eq : ∀ s : Fin (P.lSig + 1), (⟨(prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (prodStepEquiv P b.1 (i, s)).2
              (Nat.mul_comm b.1 (P.lSig + 1)))⟩ :
              Fin b.1) = i := fun s => by ext; exact hk_div s
        by_cases hm_i : S_mask z R i = true
        · simp only [hm_i, ↓reduceIte]
          let m1 : Fin P.M0 := (eRF.symm (R, yy.1)) i
          let m2 : Fin P.M0 := (eRF.symm (R, yy.2)) i
          have hraw : ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r := fun r => by
            rw [rawFiberEquiv_symm_mainRaw P b.1 R yy.1 i,
              rawFiberEquiv_symm_mainRaw P b.1 R yy.2 i]
          have hmarg : (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) =
              fun m => (1 / 2 : ℝ) * (if m = m1 then 1 else 0) +
                (1 / 2 : ℝ) * (if m = m2 then 1 else 0) := by
            ext m
            have hpt_nu : ∀ x : Word P.M0 b.1,
                (if x i = m then nu z ⟨R, yy⟩ x else 0) =
                  (1 / 2 : ℝ) * (if x i = m then if x = eRF.symm (R, yy.1) then 1 else 0 else 0) +
                  (1 / 2 : ℝ) * (if x i = m then if x = eRF.symm (R, yy.2) then 1 else 0 else 0) :=
              fun x => by dsimp only [nu]; split_ifs <;> ring
            rw [Finset.sum_congr rfl (fun x _ => hpt_nu x), Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
            have h1 : ∑ x : Word P.M0 b.1, (if x i = m then
                if x = eRF.symm (R, yy.1) then (1 : ℝ) else 0 else 0) =
                if m = m1 then 1 else 0 := by
              rw [Finset.sum_eq_single (eRF.symm (R, yy.1))]
              · simp only [eq_self, ↓reduceIte]
                change (if m1 = m then (1 : ℝ) else 0) = if m = m1 then 1 else 0
                by_cases h : m = m1
                · have h' : m1 = m := h.symm
                  simp only [h, h', ↓reduceIte]
                · have h' : m1 ≠ m := Ne.symm h
                  simp only [h, h', ↓reduceIte]
              · intro x _ hx; simp [hx]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            have h2 : ∑ x : Word P.M0 b.1, (if x i = m then
                if x = eRF.symm (R, yy.2) then (1 : ℝ) else 0 else 0) =
                if m = m2 then 1 else 0 := by
              rw [Finset.sum_eq_single (eRF.symm (R, yy.2))]
              · simp only [eq_self, ↓reduceIte]
                change (if m2 = m then (1 : ℝ) else 0) = if m = m2 then 1 else 0
                by_cases h : m = m2
                · have h' : m2 = m := h.symm
                  simp only [h, h', ↓reduceIte]
                · have h' : m2 ≠ m := Ne.symm h
                  simp only [h, h', ↓reduceIte]
              · intro x _ hx; simp [hx]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [h1, h2]
          rw [hmarg]
          have hpair_lo := pair_contact_two_point_lower T P hm hn hr m1 m2 hraw
          -- Match each coordinate `s : Fin (P.lSig + 1)` with `mainSig` and `mainTag`
          rw [Fin.sum_univ_castSucc]
          have hsig_eq : (∑ s : Fin P.lSig, stepPairFn (prodStepEquiv P b.1 (i, s.castSucc))
              (yy.1 (prodStepEquiv P b.1 (i, s.castSucc)),
               yy.2 (prodStepEquiv P b.1 (i, s.castSucc)))) =
              (1 / 2 : ℝ) * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                (if mainSig P m1.1 ℓ ≠ mainSig P m2.1 ℓ then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ℓ _ => ?_)
            have hs_lt : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig := by
              rw [hk_mod]; exact ℓ.2
            dsimp [stepPairFn]
            rw [hi_eq ℓ.castSucc]
            simp only [hm_i, ↓reduceIte, hs_lt]
            rw [hk_mod, show (ℓ.castSucc).1 = ℓ.1 from rfl]
            have hne_eq : (¬ yy.1 (prodStepEquiv P b.1 (i, ℓ.castSucc)) =
                yy.2 (prodStepEquiv P b.1 (i, ℓ.castSucc))) ↔
                (¬ mainSig P m1.1 ℓ = mainSig P m2.1 ℓ) := by
              rw [rawFiberEquiv_symm_mainSig P b.1 R yy.1 i ℓ hs_lt,
                rawFiberEquiv_symm_mainSig P b.1 R yy.2 i ℓ hs_lt]
              exact ((stepAlphaEquivSig P b.1 hs_lt).injective.ne_iff).symm
            rw [hne_eq]; ring
          have htag_eq : stepPairFn (prodStepEquiv P b.1 (i, Fin.last P.lSig))
              (yy.1 (prodStepEquiv P b.1 (i, Fin.last P.lSig)),
               yy.2 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) =
              (P.B : ℝ) * (if mainTag P m1.1 ≠ mainTag P m2.1 then (1 : ℝ) else 0) := by
            have hns : ¬ (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
              rw [hk_mod]; simp
            dsimp [stepPairFn]
            rw [hi_eq (Fin.last P.lSig)]
            simp only [hm_i, ↓reduceIte, hns]
            have hne_eq : (¬ yy.1 (prodStepEquiv P b.1 (i, Fin.last P.lSig)) =
                yy.2 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) ↔
                (¬ mainTag P m1.1 = mainTag P m2.1) := by
              rw [rawFiberEquiv_symm_mainTag P b.1 R yy.1 i hns,
                rawFiberEquiv_symm_mainTag P b.1 R yy.2 i hns]
              exact ((stepAlphaEquivTag P b.1 hns).injective.ne_iff).symm
            rw [hne_eq]
          rw [hsig_eq, htag_eq]
          linarith
        · have hm_f : S_mask z R i = false := Bool.eq_false_iff.mpr hm_i
          simp only [hm_f, Bool.false_eq_true, ↓reduceIte]
          have hzero : ∀ s : Fin (P.lSig + 1), stepPairFn (prodStepEquiv P b.1 (i, s))
              (yy.1 (prodStepEquiv P b.1 (i, s)), yy.2 (prodStepEquiv P b.1 (i, s))) = 0 :=
            fun s => by
              dsimp [stepPairFn]; rw [hi_eq s]; simp only [hm_f, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_zero (fun s _ => hzero s)]
      have hpair_avg : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestPairCostTerm P b.1 (S_mask z R)) ≤
          ∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
              (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
            γ z R yy * ∑ i : Fin b.1, if S_mask z R i then
              mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0)
              else 0 := by
        rw [hpair_eval]
        exact Finset.sum_le_sum (fun yy _ =>
          mul_le_mul_of_nonneg_left (hpair_pt yy) ((hγ_prop z R).1.1 yy))
      -- Step 3: Compare `θ_bar` vs `S_mask z R i` using `low_corr_history_mode_bound`
      have hmode_bound : ∀ i : Fin b.1,
          let θ : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ :=
            fun y => permTestTheta P (pbuf z (eRF.symm (R, y)) i)
          let S_bit : ℝ := if S_mask z R i then 1 else 0
          (1 / 4 : ℝ) * ∑ y, pFib z R y * |θ y - S_bit| ≤
            ∑ yy, γ z R yy *
              (((θ yy.1 + θ yy.2) / 2 - S_bit) *
                (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                  permTestCmain P) +
               permTestH0 P * min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2)) := by
        intro i θ S_bit
        have hθ01 : ∀ y, θ y = 0 ∨ θ y = 1 := fun y => by
          dsimp only [θ]; unfold permTestTheta; split_ifs <;> simp
        have hcorr_i := history_coupling_corr_bound (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (by norm_num) (γ z R) (hγ_prop z R).2.2.2 θ θ
        rw [(hγ_prop z R).2.1, (hγ_prop z R).2.2.1] at hcorr_i
        have hmb := low_corr_history_mode_bound (hγ_prop z R).1 (hγ_prop z R).2.1
          (hγ_prop z R).2.2.1 θ hθ01 hcorr_i
        have hS_eq : (if (1 / 2 : ℝ) ≤ probExp (pFib z R) θ then (1 : ℝ) else 0) = S_bit := by
          dsimp [S_bit, S_mask, probExp, θ]
          by_cases h :
              1 / 2 ≤ ∑ y, pFib z R y * permTestTheta P (pbuf z (eRF.symm (R, y)) i)
          · simp only [h, decide_true, ↓reduceIte]
          · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only at hmb
        rw [hS_eq] at hmb
        have hCm := permTestCmain_bounds P
        have hpt : ∀ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
            (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
            ((θ yy.1 + θ yy.2) / 2 - S_bit) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                permTestCmain P) +
            permTestH0 P * min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2) ≥
            - (P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) +
              (permTestH0 P / 2) * |θ yy.1 - θ yy.2| := by
          intro yy
          have hg_bnd := mainG_bounds T P hm hn hr (marginal_isProbDist (hnu z ⟨R, yy⟩) i)
          have hgm : |mainG T P (fun m => ∑ x : Word P.M0 b.1,
              if x i = m then nu z ⟨R, yy⟩ x else 0) - permTestCmain P| ≤ 2 * (P.B : ℝ) := by
            rw [abs_le]; constructor <;> linarith [hg_bnd.1, hg_bnd.2, hCm.1, hCm.2.1]
          have hdiff_le : |(θ yy.1 + θ yy.2) / 2 - S_bit| ≤
              (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) / 2 := by
            have heq : (θ yy.1 + θ yy.2) / 2 - S_bit =
                ((θ yy.1 - S_bit) + (θ yy.2 - S_bit)) / 2 := by ring
            rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          have hterm1 : -((P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|)) ≤
              ((θ yy.1 + θ yy.2) / 2 - S_bit) * (mainG T P (fun m => ∑ x : Word P.M0 b.1,
                if x i = m then nu z ⟨R, yy⟩ x else 0) - permTestCmain P) := by
            have habs : |((θ yy.1 + θ yy.2) / 2 - S_bit) *
                (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                  permTestCmain P)| ≤ (P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) := by
              rw [abs_mul]
              have hm1 := mul_le_mul hdiff_le hgm (abs_nonneg _)
                (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))
              linarith
            linarith [(abs_le.mp habs).1]
          have hmin_eq : min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2) =
              (1 / 2 : ℝ) * (1 - |θ yy.1 - θ yy.2|) * 0 + (1 / 2 : ℝ) * |θ yy.1 - θ yy.2| := by
            rcases hθ01 yy.1 with h1 | h1 <;> rcases hθ01 yy.2 with h2 | h2
            · rw [h1, h2]; norm_num [min_def]
            · rw [h1, h2]; norm_num [min_def]
            · rw [h1, h2]; norm_num [min_def]
            · rw [h1, h2]; norm_num [min_def]
          have hmin_eq' : min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2) =
              (1 / 2 : ℝ) * |θ yy.1 - θ yy.2| := by linarith
          rw [hmin_eq']
          linarith
        have havg_i := Finset.sum_le_sum (fun yy _ =>
          mul_le_mul_of_nonneg_left (hpt yy) ((hγ_prop z R).1.1 yy))
        have hS_l : (∑ yy, γ z R yy * (-(P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) +
            (permTestH0 P / 2) * |θ yy.1 - θ yy.2|)) =
            -(2 * (P.B : ℝ)) * probExp (pFib z R) (fun y => |θ y - S_bit|) +
            (permTestH0 P / 2) * ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| := by
          have hl_sum : ∑ yy, γ z R yy * |θ yy.1 - S_bit| =
              probExp (pFib z R) (fun y => |θ y - S_bit|) := by
            rw [Fintype.sum_prod_type]
            unfold probExp
            refine Finset.sum_congr rfl (fun y1 _ => by
              have hml : ∑ y2, γ z R (y1, y2) = pFib z R y1 := by
                rw [← (hγ_prop z R).2.1]; rfl
              dsimp only; rw [← Finset.sum_mul, hml])
          have hr_sum : ∑ yy, γ z R yy * |θ yy.2 - S_bit| =
              probExp (pFib z R) (fun y => |θ y - S_bit|) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            unfold probExp
            refine Finset.sum_congr rfl (fun y2 _ => by
              have hmr : ∑ y1, γ z R (y1, y2) = pFib z R y2 := by
                rw [← (hγ_prop z R).2.2.1]; rfl
              dsimp only; rw [← Finset.sum_mul, hmr])
          have hpt2 : ∀ yy, γ z R yy * (-(P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) +
              (permTestH0 P / 2) * |θ yy.1 - θ yy.2|) =
              -(P.B : ℝ) * (γ z R yy * |θ yy.1 - S_bit|) -
                (P.B : ℝ) * (γ z R yy * |θ yy.2 - S_bit|) +
                (permTestH0 P / 2) * (γ z R yy * |θ yy.1 - θ yy.2|) := fun yy => by ring
          rw [Finset.sum_congr rfl (fun yy _ => hpt2 yy), Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            hl_sum, hr_sum]
          ring
        have hH0_slack : (1 : ℝ) ≤ permTestH0 P / 2 - 8 * (P.B : ℝ) := by
          have hs0_big : 2 ^ 14 * 32 * P.B ≤ P.s0 := permTest_s0_ge_pow19_B P
          have hs0R : (2 ^ 19 : ℝ) * (P.B : ℝ) ≤ (P.s0 : ℝ) := by exact_mod_cast hs0_big
          have hBR : (100 : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast P.B_pos
          unfold permTestH0
          linarith
        have h1_mul : (∑ yy, γ z R yy * |θ yy.1 - θ yy.2|) ≤
            (permTestH0 P / 2) * (∑ yy, γ z R yy * |θ yy.1 - θ yy.2|) -
            8 * (P.B : ℝ) * (∑ yy, γ z R yy * |θ yy.1 - θ yy.2|) := by
          have hnn : 0 ≤ ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| :=
            Finset.sum_nonneg (fun yy _ => mul_nonneg ((hγ_prop z R).1.1 yy) (abs_nonneg _))
          have hm0 := mul_le_mul_of_nonneg_right hH0_slack hnn
          rw [one_mul, sub_mul, mul_assoc 8 (P.B : ℝ)] at hm0
          exact hm0
        have hm_eq := hmb.1
        have hdiff_ge := hmb.2
        have hE_le : probExp (pFib z R) (fun y => |θ y - S_bit|) ≤
            4 * ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| := by linarith
        have hB_nn : (0 : ℝ) ≤ 2 * (P.B : ℝ) := by positivity
        have hBE_le : 2 * (P.B : ℝ) * probExp (pFib z R) (fun y => |θ y - S_bit|) ≤
            8 * (P.B : ℝ) * ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| := by
          have hmul := mul_le_mul_of_nonneg_left hE_le hB_nn
          have hrew : 2 * (P.B : ℝ) * (4 * ∑ yy, γ z R yy * |θ yy.1 - θ yy.2|) =
              8 * (P.B : ℝ) * ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| := by ring
          exact hrew ▸ hmul
        unfold probExp at hm_eq hS_l hBE_le
        linarith
      -- Combine Steps 1, 2, 3 for fixed `R`
      have htheta_eq : ∀ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
          (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k), ∀ i : Fin b.1,
          (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) =
          (permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
            permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2 := by
        intro yy i
        have hpt_nu : ∀ x : Word P.M0 b.1,
            nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i) =
              (1 / 2 : ℝ) * ((if x = eRF.symm (R, yy.1) then (1 : ℝ) else 0) *
                permTestTheta P (pbuf z x i)) +
              (1 / 2 : ℝ) * ((if x = eRF.symm (R, yy.2) then (1 : ℝ) else 0) *
                permTestTheta P (pbuf z x i)) := fun x => by
          dsimp only [nu]; ring
        rw [Finset.sum_congr rfl (fun x _ => hpt_nu x), Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 : ∑ x : Word P.M0 b.1,
            (if x = eRF.symm (R, yy.1) then (1 : ℝ) else 0) * permTestTheta P (pbuf z x i) =
            permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) := by
          rw [Finset.sum_eq_single (eRF.symm (R, yy.1))]
          · simp
          · intro x _ hx; simp [hx]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        have hs2 : ∑ x : Word P.M0 b.1,
            (if x = eRF.symm (R, yy.2) then (1 : ℝ) else 0) * permTestTheta P (pbuf z x i) =
            permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i) := by
          rw [Finset.sum_eq_single (eRF.symm (R, yy.2))]
          · simp
          · intro x _ hx; simp [hx]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [hs1, hs2]; ring
      have hsum_mode := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmode_bound i)
      rw [← Finset.mul_sum] at hsum_mode
      have hswap_yy : (∑ i : Fin b.1, ∑ yy, γ z R yy *
          (((permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
              permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2 -
            (if S_mask z R i then (1 : ℝ) else 0)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
              permTestCmain P) +
           permTestH0 P * min
             ((permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
                permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2)
             (1 - (permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
                permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2))) +
          (∑ yy, γ z R yy * ∑ i : Fin b.1, if S_mask z R i then
            mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0)
            else 0) -
          ∑ i : Fin b.1, (if S_mask z R i then permTestCmain P else 0) =
          ∑ yy, γ z R yy * ∑ i : Fin b.1,
            ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                permTestCmain P) +
             permTestH0 P * min
               (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
               (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))) := by
        rw [Finset.sum_comm]
        have hconst_i : ∑ i : Fin b.1, (if S_mask z R i then permTestCmain P else 0) =
            ∑ yy, γ z R yy * ∑ i : Fin b.1, (if S_mask z R i then permTestCmain P else 0) := by
          rw [← Finset.sum_mul, (hγ_prop z R).1.2, one_mul]
        rw [hconst_i, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun yy _ => ?_)
        rw [← Finset.mul_sum, ← mul_add, ← mul_sub]
        congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [htheta_eq yy i]
        by_cases hm_i : S_mask z R i = true
        · simp only [hm_i, ↓reduceIte]; ring
        · have hm_f : S_mask z R i = false := Bool.eq_false_iff.mpr hm_i
          simp only [hm_f, Bool.false_eq_true, ↓reduceIte]; ring
      linarith
    have havg_R := Finset.sum_le_sum (fun R (_ : R ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hR_bound R) ((hpRaw_prob z).1 R))
    have hR_rhs : ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
        ((∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
            (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          γ z R yy * ∑ i : Fin b.1,
            ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
              (mainG T P (fun m =>
                  ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                permTestCmain P) +
             permTestH0 P * min
               (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
               (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)))) -
          shannonEntropy (pFib z R) + (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ))) =
        (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
          ∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
              (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
            γ z R yy * ∑ i : Fin b.1,
              ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
                (mainG T P (fun m =>
                    ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                  permTestCmain P) +
               permTestH0 P * min
                 (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
                 (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)))) -
        (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R * shannonEntropy (pFib z R)) +
        ∑ R : Fin b.1 → Fin 4 → Fin P.q,
          pRaw z R * ((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun R _ => by ring)
    have hR_cst : ∑ R : Fin b.1 → Fin 4 → Fin P.q,
        pRaw z R * ((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ))) =
        (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) := by
      rw [← Finset.sum_mul, (hpRaw_prob z).2, one_mul]
    have hR_lam : ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
        (∑ yy, γ z R yy * ∑ i : Fin b.1,
          ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
              permTestCmain P) +
           permTestH0 P * min
             (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
             (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)))) =
        ∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
          ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
             (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun R _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun yy _ => by dsimp [lam]; ring))
    rw [hR_rhs, hR_cst, hR_lam] at havg_R
    linarith
  have havg_z := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hsingle_z z) (hw.1 z))
  have hz_lhs : ∑ z : ι, w z *
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z) +
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
          (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
            (permTestStepSlack P b.1 (S_mask z R)) +
           (1 / 4 : ℝ) * ∑ i : Fin b.1,
             ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
               pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
                 (if S_mask z R i then (1 : ℝ) else 0)|)) =
      (∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z))) +
      ∑ z : ι, w z * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1,
           ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
             pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
               (if S_mask z R i then (1 : ℝ) else 0)|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => by ring)
  have hz_rhs : ∑ z : ι, w z *
      ((∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
           (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) -
        shannonEntropy (px z) + (b.1 : ℝ) * log2 (P.M0 : ℝ)) =
      (∑ z : ι, w z * ∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
           (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) -
      (∑ z : ι, w z * shannonEntropy (px z)) +
      ∑ z : ι, w z * ((b.1 : ℝ) * log2 (P.M0 : ℝ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => by ring)
  have hz_cst : ∑ z : ι, w z * ((b.1 : ℝ) * log2 (P.M0 : ℝ)) = (b.1 : ℝ) * log2 (P.M0 : ℝ) := by
    rw [← Finset.sum_mul, hw.2, one_mul]
  rw [hz_lhs, hz_rhs, hz_cst] at havg_z
  have htot_le : (∑ z : ι, w z * (gammaCorr z + gammaBuf z)) +
      (∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z))) +
      (∑ z : ι, w z * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
           pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
             (if S_mask z R i then (1 : ℝ) else 0)|)) ≤ s_tot := by
    have h61_rew : (∑ z : ι, w z * ∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
           (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) +
        ∑ z : ι, w z * (gammaCorr z + gammaBuf z) ≤
        (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) + s_tot := by
      have hl_rew : ∑ z : ι, w z * ((∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
          ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
             (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) +
          gammaCorr z + gammaBuf z) =
          (∑ z : ι, w z * ∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
            ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
                permTestCmain P) +
             permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
               (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) +
          ∑ z : ι, w z * (gammaCorr z + gammaBuf z) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun z _ => by ring)
      linarith [h61.2.2, hl_rew]
    linarith
  have hs_nn : 0 ≤ s_tot := by
    have h1 : 0 ≤ ∑ z : ι, w z * (gammaCorr z + gammaBuf z) :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hw.1 z) (add_nonneg (h61.1 z) (h61.2.1 z)))
    have h2 : 0 ≤ ∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z)) :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hw.1 z) (hraw_nn z))
    have h3 : 0 ≤ ∑ z : ι, w z * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw z R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
           pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
             (if S_mask z R i then (1 : ℝ) else 0)|) :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hw.1 z) (Finset.sum_nonneg (fun R _ =>
        mul_nonneg ((hpRaw_prob z).1 R) (add_nonneg (hslack_nn z R) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            mul_nonneg ((hpFib_prob z R).1 _) (abs_nonneg _)))))))))
    linarith
  exact ⟨hs_nn, fun z => ⟨h61.1 z, h61.2.1 z⟩, hraw_nn, hslack_nn, htot_le⟩


end Soundness6AB

end UMT2
