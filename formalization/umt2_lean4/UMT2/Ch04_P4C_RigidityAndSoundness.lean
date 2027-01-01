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
public import UMT2.Ch04_P3_Combinatorics
public import UMT2.Ch04_P4A_OneRoleCoupling
public import UMT2.Ch04_P4B_QRoleAndExtraction
public import UMT2.Ch04_P4C1_RigidityRepairAndStep4
public import UMT2.Ch04_P4C2_RigidityStep4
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
# UMT-2 Chapter 4 Part 4C: Rigidity, Soundness Core & Gap Transfer
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section RigidityAndSoundness

private lemma p4c_ite_true_eq {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp [hc]
  · exact (hc h).elim

private lemma p4c_ite_false_eq {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : ¬c) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact (h hc).elim
  · simp [hc]

/-! ### Module 6E: §5.2-§5.5 Rigidity, `permTest_soundness`, `permTest_equality_iff`,
    `permTest_gap_transfer` -/

private def ptLLoad (P : CompilerParams) {n_len : ℕ}
    (p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4) (r : Fin 4) (j : Fin n_len) : ℕ :=
  ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, if p1 i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0

private def ptTTarget (P : CompilerParams) (r : Fin 4) : ℕ :=
  ∑ ℓ : Fin P.lSig, if sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0

private noncomputable def ptBadMInv (T : PermTest) (P : CompilerParams) (n_len : ℕ)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) : Finset (Fin n_len) :=
  Finset.univ.filter (fun i : Fin n_len =>
    ¬ ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
      (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
      T.accept (colorMatchVec P.mWords j) = true)

private noncomputable def ptJi (T : PermTest) (P : CompilerParams) (n_len : ℕ)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (i : Fin n_len) : ℕ :=
  if h : ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
      (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
      T.accept (colorMatchVec P.mWords j) = true
  then Classical.choose h else 0

private noncomputable def ptGammaI (T : PermTest) (P : CompilerParams) (n_len : ℕ)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (i : Fin n_len) : ℕ :=
  if h : ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
      (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
      T.accept (colorMatchVec P.mWords j) = true
  then Classical.choose (Classical.choose_spec h).2 else 0

private noncomputable def ptSigma4 (T : PermTest) (P : CompilerParams) (hq : 0 < P.q)
    (n_len : ℕ) (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (i : Fin n_len) (ℓ : Fin P.lSig) : Equiv.Perm (Fin P.q) :=
  if ℓ = mIdx then
    Equiv.ofBijective (fun t : Fin P.q =>
        ⟨affineMarker P.q (ptJi T P n_len σ1 mIdx i) (ptGammaI T P n_len σ1 mIdx i) t.1,
          Nat.mod_lt _ hq⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨permTest_aff_inj P hq (ptJi T P n_len σ1 mIdx i) (ptGammaI T P n_len σ1 mIdx i),
          rfl⟩)
  else σ1 i ℓ

private lemma permTest_aux_nonLat_sum (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (M : ForcedCenterModel T P n_len) (e0 : ℝ)
    (hM_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len M J ≤ (n_len : ℝ) * e0) :
    (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
      ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
        permTestJMask P (fun _ _ => true) Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
          (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
            then (1 : ℝ) else 0)) ≤ (n_len : ℝ) * e0 := by
  classical
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hnear_PL := permTest_near_PL P hq
  let zAll1 : Fin n_len → Fin 4 → Bool := fun _ _ => true
  have hzAll1_valid := permTestJMask_valid P zAll1
  have hM_lat := hM_probe (permTestJMask P zAll1) hzAll1_valid
  have hpt : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
      (hJnz : permTestJMask P zAll1 Rq ≠ 0) (sq : Fin P.q → M.Seed) (i : Fin n_len),
      (∑ ℓ : Fin P.lSig, if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
        then (1 : ℝ) else 0) ≤
      ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) := by
    intro Rq hJnz sq i
    have hraw_lat : ∀ s : Fin 4, isLatinTuple P.q (fun r => Rq r i s) = true := fun s => by
      rcases hzAll1_valid.2.2 Rq hJnz i s with hp | hl
      · exfalso
        have hnz : maskSlotDist P.q true (fun r => Rq r i s) ≠ 0 := by
          intro h0; apply hJnz; unfold permTestJMask
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (Finset.prod_eq_zero (Finset.mem_univ s) (by simpa [zAll1] using h0))
        have hl' := (maskSlotDist_props hq true).2.2 (fun r => Rq r i s) hnz
        simp only [↓reduceIte] at hl'
        have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i s)
        linarith [(hV.1 hp).2.2, (hV.2.1 hl').2.2]
      · exact hl
    have hpr := probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
      (fun ℓ r => M.C (Rq r) (sq r) i ℓ) (fun s => Or.inr (hraw_lat s))
    rw [hpr.2.1]
    have hsig_ge : ∀ ℓ : Fin P.lSig,
        (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
          then (32 : ℝ) else 0) ≤
        (P.aSig ℓ.1 : ℝ) * ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (fun r => M.C (Rq r) (sq r) i ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
      intro ℓ
      have hev := (permTest_sig_step_eval P ℓ (fun r => M.C (Rq r) (sq r) i ℓ)
        (fun r => Rq r i (sigRawSlot P ℓ))
        (Or.inr (hraw_lat (sigRawSlot P ℓ)))).1 (hraw_lat (sigRawSlot P ℓ))
      have ha64 : (64 * (P.q : ℝ)) ≤ (P.aSig ℓ.1 : ℝ) := by
        have h1 : 64 * P.q ≤ P.aSig ℓ.1 := by
          unfold CompilerParams.aSig CompilerParams.wSig
          have := Nat.one_le_two_pow (n := ℓ.1); nlinarith
        exact_mod_cast h1
      by_cases hC : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = true
      · simp only [hC, Bool.true_eq_false, ↓reduceIte, hev.2.1 hC, mul_zero, le_rfl]
      · have hCf : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false :=
          Bool.eq_false_iff.mpr hC
        simp only [hCf, ↓reduceIte]
        have hmul := mul_le_mul ha64 (hev.2.2 hCf) (by positivity) (by positivity)
        have hrew : (64 * (P.q : ℝ)) * (1 / (2 * (P.q : ℝ))) = 32 := by
          field [hqR.ne']
        linarith
    have hsig_sum : (32 : ℝ) * (∑ ℓ : Fin P.lSig,
        if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0) ≤
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (fun r => M.C (Rq r) (sq r) i ℓ) idx) : ℝ)) -
            (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
      calc
        _ = ∑ ℓ : Fin P.lSig, if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
              then (32 : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ℓ _ => by split_ifs <;> ring)
        _ ≤ _ := Finset.sum_le_sum (fun ℓ _ => hsig_ge ℓ)
    have hpsi_ge : ∀ η, -(P.K : ℝ) ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
        (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) := fun η => by
      have ha : |(probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ)| ≤ (P.K : ℝ) := by
        exact_mod_cast abs_probePsiQ_le_K T P hm hn hr
          (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η)
      exact (abs_le.mp ha).1
    have hpn := (probeNoiseProb_props P (fun r => Rq r i)
      (fun ℓ r => M.C (Rq r) (sq r) i ℓ)).1
    by_cases hzero : (∑ ℓ : Fin P.lSig,
        if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0) = 0
    · rw [hzero]
      have hC_all : ∀ ℓ : Fin P.lSig, isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) =
          true := by
        intro ℓ; by_contra hnt
        have hf : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false :=
          Bool.eq_false_iff.mpr hnt
        have h1 := Finset.single_le_sum
          (f := fun ℓ' : Fin P.lSig =>
            if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ') = false
            then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ)
        simp only [hf, ↓reduceIte] at h1
        linarith
      have hsig0 : ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (fun r => M.C (Rq r) (sq r) i ℓ) idx) : ℝ)) -
            (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) = 0 :=
        Finset.sum_eq_zero (fun ℓ _ => by
          have hev := (permTest_sig_step_eval P ℓ (fun r => M.C (Rq r) (sq r) i ℓ)
            (fun r => Rq r i (sigRawSlot P ℓ))
            (Or.inr (hraw_lat (sigRawSlot P ℓ)))).1 (hraw_lat (sigRawSlot P ℓ))
          rw [hev.2.1 (hC_all ℓ), mul_zero])
      have hpsi_nn : ∀ η : ProbeNoiseSpace P,
          0 ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) := fun η => by
        unfold probePsiQ
        set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η
        have hnear : ∀ ℓ : Fin P.lSig,
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
            F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 1 := fun ℓ => by
          have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
              applyDisjointErr (fun r => M.C (Rq r) (sq r) i ℓ) (η.1 ℓ) := by
            funext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
          rw [hsig_eq]
          have hpl := hnear_PL _ (η.1 ℓ) (Or.inr (hC_all ℓ))
          simp only [hC_all ℓ, ↓reduceIte] at hpl; exact hpl
        have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
          rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
        have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
          intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
        have hnp : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
          rw [hraw_eq 3]; by_contra hpt
          have hp : isPureTuple P.q hq (fun r => Rq r i 3) = true :=
            bool_eq_true_of_ne_false hpt
          have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
          linarith [(hV.1 hp).2.2, (hV.2.1 (hraw_lat 3)).2.2]
        have hzR : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)) =
            fun _ => 1 := by
          funext k; rw [hraw_eq]; exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hraw_lat _)).2.2
        have hzS : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
            F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
            fun _ => 1 := by
          funext ℓ; exact (hnear _).2
        simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp, hzR, hzS]
        cases findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
        | none => positivity
        | some j =>
          exact_mod_cast psiPolyQ_const_nonneg P.mWords P.nOps (opRelList T)
            (wordNameIdx T) T.accept j
            (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
            (fun r _ => hn ▸ wordNameIdx_lt T r)
            1 (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
      rw [hsig0, zero_add]
      exact mul_nonneg heps_pos.le (Finset.sum_nonneg (fun η _ => mul_nonneg (hpn.1 η) (hpsi_nn
          η)))
    · have hge1 : (1 : ℝ) ≤ ∑ ℓ : Fin P.lSig,
          if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0 := by
        by_contra hlt
        have h0 : ∀ ℓ : Fin P.lSig, isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) =
            true := by
          intro ℓ; by_contra hnt
          have hf : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false :=
            Bool.eq_false_iff.mpr hnt
          have h1 := Finset.single_le_sum
            (f := fun ℓ' : Fin P.lSig =>
              if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ') = false
              then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ)
          simp only [hf, ↓reduceIte] at h1
          exact hlt h1
        apply hzero
        exact Finset.sum_eq_zero (fun ℓ _ => by
          simp only [h0 ℓ, Bool.true_eq_false, ↓reduceIte])
      have hpsi_sum : -(P.eps : ℝ) * (P.K : ℝ) ≤ (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P,
          probeNoiseProb P η * (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) := by
        have h1 : -(P.K : ℝ) ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) := calc
          -(P.K : ℝ) = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (-(P.K : ℝ)) := by
              rw [← Finset.sum_mul, hpn.2, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (hpsi_ge η) (hpn.1
              η))
        have h2 := mul_le_mul_of_nonneg_left h1 heps_pos.le
        rw [mul_neg, ← neg_mul] at h2
        exact h2
      have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
      have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
        unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
      have hK_le : P.K ≤ P.epsInv := by
        unfold CompilerParams.epsInv
        have := P.lSig_pos; have := P.Gprod_pos; have := hq
        calc P.K = 1 * P.K * 1 * 1 := by ring
          _ ≤ (1000 * P.q) * P.K * (P.lSig + 1) * P.Gprod :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega))
                (by omega)
      have hepsK : (P.eps : ℝ) * (P.K : ℝ) ≤ 1 := by
        have h1 : (P.K : ℝ) ≤ (P.epsInv : ℝ) := by exact_mod_cast hK_le
        have h2 := mul_le_mul_of_nonneg_left h1 heps_pos.le
        rw [heps_inv] at h2; exact h2
      linarith
  have hsum_step : (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, permTestJMask P zAll1 Rq *
      ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) * ∑ i : Fin n_len,
        ∑ ℓ : Fin P.lSig, if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
          then (1 : ℝ) else 0) ≤ (n_len : ℝ) * e0 := by
    refine le_trans (Finset.sum_le_sum (fun Rq _ => ?_)) hM_lat
    by_cases hJnz : permTestJMask P zAll1 Rq = 0
    · simp [hJnz]
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun sq _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => hpt Rq hJnz sq i))
        (Finset.prod_nonneg (fun r _ => M.hpSeed.1 _)))) (hzAll1_valid.1.1 Rq)
  have hswap_out : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
      ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, permTestJMask P zAll1 Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
          (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
            then (1 : ℝ) else 0)) =
      ∑ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
        ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
            then (1 : ℝ) else 0 := by
    have h1 : ∀ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
        ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0) =
        ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, permTestJMask P zAll1 Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) =
                false then (1 : ℝ) else 0) :=
      fun Rq => by
        calc permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
              ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                  then (1 : ℝ) else 0)
            = ∑ sq : Fin P.q → M.Seed, ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                permTestJMask P zAll1 Rq * ((∏ r, M.pSeed (sq r)) *
                  (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                    then (1 : ℝ) else 0)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun sq _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, ∑ sq : Fin P.q → M.Seed,
                permTestJMask P zAll1 Rq * ((∏ r, M.pSeed (sq r)) *
                  (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                    then (1 : ℝ) else 0)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, permTestJMask P zAll1 Rq *
                ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                  (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                    then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => ?_))
              rw [← Finset.mul_sum]
    conv_rhs => rw [Finset.sum_congr rfl (fun Rq _ => h1 Rq), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => (Finset.sum_comm).symm)
  rw [hswap_out]; exact hsum_step
-- Apply `coloring_lemma_5_1` to each `(i, ℓ)`

private lemma permTest_aux_slot_pair (P : CompilerParams) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (a b : Fin P.q) :
    (∑ tup : Fin P.q → Fin P.q, maskSlotDist P.q true tup *
      (if tup ⟨0, hq⟩ = a ∧ tup ⟨1, by omega⟩ = b then (1 : ℝ) else 0)) =
    (1 / (P.q : ℝ)) * (if b = a then (0 : ℝ) else 1 / ((P.q : ℝ) - 1)) := by
  classical
  let r0_q : Fin P.q := ⟨0, hq⟩
  let r1_q : Fin P.q := ⟨1, by omega⟩
  have hne01_q : r0_q ≠ r1_q := fun h => absurd (congrArg Fin.val h) (by norm_num)
  have hrew : (∑ tup : Fin P.q → Fin P.q, maskSlotDist P.q true tup *
      (if tup r0_q = a ∧ tup r1_q = b then (1 : ℝ) else 0)) =
      ∑ π : Equiv.Perm (Fin P.q), if π r0_q = a ∧ π r1_q = b then
        1 / (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) else 0 := by
    unfold maskSlotDist; simp only [↓reduceIte]
    have hpt : ∀ tup : Fin P.q → Fin P.q,
        ((∑ π : Equiv.Perm (Fin P.q), if (fun r => π r) = tup then (1 : ℝ) else 0) /
          (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ)) *
          (if tup r0_q = a ∧ tup r1_q = b then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin P.q),
          if (fun r => π r) = tup ∧ π r0_q = a ∧ π r1_q = b then
            1 / (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) else 0 := fun tup => by
      rw [finset_sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl (fun π _ => ?_)
      by_cases hp : (fun r => π r) = tup
      · have h0 : π r0_q = tup r0_q := congrFun hp r0_q
        have h1 : π r1_q = tup r1_q := congrFun hp r1_q
        rw [h0, h1]; by_cases hc : tup r0_q = a ∧ tup r1_q = b <;> simp [hp, hc]
      · simp [hp]
    rw [Finset.sum_congr rfl (fun tup _ => hpt tup), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (fun r => π r)]
    · by_cases hc : π r0_q = a ∧ π r1_q = b <;> simp [hc]
    · intro tup _ hne; simp [hne.symm]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rw [hrew, perm_two_coord_offdiag (by omega : 2 ≤ P.q) r0_q r1_q hne01_q a b]
  have hqm1 : ((P.q - 1 : ℕ) : ℝ) = (P.q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
  by_cases hba : b = a
  · simp [hba]
  · rw [p4c_ite_true_eq _ _ hba, p4c_ite_false_eq _ _ hba, hqm1, one_div, one_div, one_div,
      mul_inv]

private lemma permTest_aux_Jlat_pair (P : CompilerParams) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (x x' : Fin (n_len * 4) → Fin P.q) :
    (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
      permTestJMask P (fun _ _ => true) Rq *
      (if rawSlotFlatEquiv P.q n_len (Rq ⟨0, hq⟩) = x ∧
          rawSlotFlatEquiv P.q n_len (Rq ⟨1, by omega⟩) = x' then (1 : ℝ) else 0)) =
    (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) *
      ∏ k : Fin (n_len * 4), if x' k = x k then (0 : ℝ) else 1 / ((P.q : ℝ) - 1) := by
  classical
  let eSlotRaw : (Fin n_len → Fin 4 → Fin P.q) ≃ (Fin (n_len * 4) → Fin P.q) :=
    rawSlotFlatEquiv P.q n_len
  let zAll1 : Fin n_len → Fin 4 → Bool := fun _ _ => true
  let r0_q : Fin P.q := ⟨0, hq⟩
  let r1_q : Fin P.q := ⟨1, by omega⟩
  let eSlot : (Fin n_len → Fin 4 → (Fin P.q → Fin P.q)) ≃
      (Fin P.q → Fin n_len → Fin 4 → Fin P.q) :=
    { toFun := fun g r i s => g i s r
      invFun := fun Rq i s r => Rq r i s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eSlot]
  let idx4 (i : Fin n_len) (s : Fin 4) : Fin (n_len * 4) := ⟨i.1 * 4 + s.1, by
    calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
      _ = (i.1 + 1) * 4 := by ring
      _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩
  have hiff : ∀ g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q),
      (eSlotRaw (eSlot g r0_q) = x ∧ eSlotRaw (eSlot g r1_q) = x') ↔
      ∀ i : Fin n_len, ∀ s : Fin 4,
        g i s r0_q = x (idx4 i s) ∧ g i s r1_q = x' (idx4 i s) := fun g => by
    constructor <;> intro h
    · intro i s
      have h0 := congrFun h.1 (idx4 i s); have h1 := congrFun h.2 (idx4 i s)
      dsimp [eSlotRaw, rawSlotFlatEquiv, eSlot, idx4] at h0 h1
      have hi : (⟨(i.1 * 4 + s.1) / 4, by
          have : (i.1 * 4 + s.1) / 4 = i.1 := by
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
              Nat.div_eq_of_lt s.2, zero_add]
          omega⟩ : Fin n_len) = i := by
        apply Fin.ext; dsimp only
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
          Nat.div_eq_of_lt s.2, zero_add]
      have hs : (⟨(i.1 * 4 + s.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s := by
        apply Fin.ext; dsimp only
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
      rw [hi, hs] at h0 h1; exact ⟨h0, h1⟩
    · constructor <;> funext k
      · have hk := h ⟨k.1 / 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
          ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
        have hkeq : idx4 ⟨k.1 / 4,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
            ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩ = k := by
          apply Fin.ext; dsimp [idx4]; have := Nat.div_add_mod k.1 4; omega
        rw [hkeq] at hk; exact hk.1
      · have hk := h ⟨k.1 / 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
          ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
        have hkeq : idx4 ⟨k.1 / 4,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
            ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩ = k := by
          apply Fin.ext; dsimp [idx4]; have := Nat.div_add_mod k.1 4; omega
        rw [hkeq] at hk; exact hk.2
  have hprod_g : ∀ g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q),
      permTestJMask P zAll1 (eSlot g) *
        (if eSlotRaw (eSlot g r0_q) = x ∧ eSlotRaw (eSlot g r1_q) = x' then (1 : ℝ) else 0) =
      ∏ i : Fin n_len, ∏ s : Fin 4, maskSlotDist P.q true (g i s) *
        (if g i s r0_q = x (idx4 i s) ∧ g i s r1_q = x' (idx4 i s) then (1 : ℝ) else 0) := by
    intro g; unfold permTestJMask; dsimp [eSlot, zAll1]
    by_cases hg : ∀ i s, g i s r0_q = x (idx4 i s) ∧ g i s r1_q = x' (idx4 i s)
    · have hg0 : eSlotRaw (fun i s => g i s r0_q) = x ∧
          eSlotRaw (fun i s => g i s r1_q) = x' := (hiff g).mpr hg
      rw [p4c_ite_true_eq _ _ hg0, mul_one]
      refine Finset.prod_congr rfl (fun i _ =>
        Finset.prod_congr rfl (fun s _ => by rw [p4c_ite_true_eq _ _ (hg i s), mul_one]))
    · have hg0 : ¬ (eSlotRaw (fun i s => g i s r0_q) = x ∧
          eSlotRaw (fun i s => g i s r1_q) = x') :=
        fun h => hg ((hiff g).mp h)
      rw [p4c_ite_false_eq _ _ hg0, mul_zero]
      have hex : ∃ i0 s0, ¬ (g i0 s0 r0_q = x (idx4 i0 s0) ∧
          g i0 s0 r1_q = x' (idx4 i0 s0)) := by
        by_contra hno; apply hg; intro i s; by_contra hne; exact hno ⟨i, s, hne⟩
      obtain ⟨i0, s0, hne⟩ := hex
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      exact Finset.prod_eq_zero (Finset.mem_univ s0) (by rw [p4c_ite_false_eq _ _ hne, mul_zero])
  let F_fac : Fin n_len → (Fin 4 → (Fin P.q → Fin P.q)) → ℝ := fun i fi =>
    ∏ s : Fin 4, maskSlotDist P.q true (fi s) *
      (if fi s r0_q = x (idx4 i s) ∧ fi s r1_q = x' (idx4 i s) then (1 : ℝ) else 0)
  rw [Finset.sum_congr rfl (fun g _ => hprod_g g)]
  change (∑ g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q), ∏ i : Fin n_len, F_fac i (g i)) = _
  rw [← Fintype.prod_sum F_fac]
  have hfac_i : ∀ i : Fin n_len, (∑ f : Fin 4 → (Fin P.q → Fin P.q), F_fac i f) =
      ∏ s : Fin 4, (1 / (P.q : ℝ)) * (if x' (idx4 i s) = x (idx4 i s) then (0 : ℝ)
        else 1 / ((P.q : ℝ) - 1)) := fun i => by
    let G_fac : Fin 4 → (Fin P.q → Fin P.q) → ℝ := fun s tup =>
      maskSlotDist P.q true tup * (if tup r0_q = x (idx4 i s) ∧ tup r1_q = x' (idx4 i s)
        then (1 : ℝ) else 0)
    change (∑ f : Fin 4 → (Fin P.q → Fin P.q), ∏ s : Fin 4, G_fac s (f s)) = _
    rw [← Fintype.prod_sum G_fac]
    exact Finset.prod_congr rfl (fun s _ => permTest_aux_slot_pair P hq hq32 _ _)
  simp_rw [hfac_i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hpow : ((1 / (P.q : ℝ)) ^ 4) ^ n_len = (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) := by
    rw [← pow_mul, mul_comm 4 n_len, zpow_neg, zpow_natCast, one_div_pow, one_div]
  have hprod_k : (∏ i : Fin n_len, ∏ s : Fin 4,
      if x' (idx4 i s) = x (idx4 i s) then (0 : ℝ) else 1 / ((P.q : ℝ) - 1)) =
      ∏ k : Fin (n_len * 4), if x' k = x k then (0 : ℝ) else 1 / ((P.q : ℝ) - 1) := by
    let ePair : Fin n_len × Fin 4 ≃ Fin (n_len * 4) :=
      { toFun := fun is => idx4 is.1 is.2
        invFun := fun k =>
          (⟨k.1 / 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩,
           ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨i, s⟩ => by
          ext
          · dsimp only [idx4]
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
              Nat.div_eq_of_lt s.2, zero_add]
          · dsimp only [idx4]
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        right_inv := fun k => by ext; dsimp only [idx4]; have := Nat.div_add_mod k.1 4; omega }
    rw [← Equiv.prod_comp ePair, Fintype.prod_prod_type]; rfl
  rw [hpow, hprod_k]
-- Apply `coloring_lemma_5_1` for every `(i, ℓ)`

private lemma permTest_aux_col_ex (P : CompilerParams) {T : PermTest}
    (hq : 0 < P.q) (hq32 : 32 ≤ P.q) (n_len : ℕ) (hn_pos : 0 < n_len)
    (M : ForcedCenterModel T P n_len) (i : Fin n_len) (ℓ : Fin P.lSig) :
    ∃ (k : Fin (n_len * 4)) (σ : Equiv.Perm (Fin P.q)),
      ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
        (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
          (if M.C ((rawSlotFlatEquiv P.q n_len).symm x) s i ℓ ≠ σ (x k)
            then (1 : ℝ) else 0) ≤
      (100000 * (P.q : ℝ) ^ 2) *
        (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
          permTestJMask P (fun _ _ => true) Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
              then (1 : ℝ) else 0)) := by
  classical
  let eSlotRaw : (Fin n_len → Fin 4 → Fin P.q) ≃ (Fin (n_len * 4) → Fin P.q) :=
    rawSlotFlatEquiv P.q n_len
  let zAll1 : Fin n_len → Fin 4 → Bool := fun _ _ => true
  have hzAll1_valid := permTestJMask_valid P zAll1
  let r0_q : Fin P.q := ⟨0, hq⟩
  let r1_q : Fin P.q := ⟨1, by omega⟩
  have hne01_q : r0_q ≠ r1_q := fun h => absurd (congrArg Fin.val h) (by norm_num)
  have hJlat_pair : ∀ x x' : Fin (n_len * 4) → Fin P.q,
      (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, permTestJMask P zAll1 Rq *
        (if eSlotRaw (Rq r0_q) = x ∧ eSlotRaw (Rq r1_q) = x' then (1 : ℝ) else 0)) =
      (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) *
        ∏ k : Fin (n_len * 4), if x' k = x k then (0 : ℝ) else 1 / ((P.q : ℝ) - 1) :=
    fun x x' => permTest_aux_Jlat_pair P hq hq32 n_len x x'
  obtain ⟨k, σ, hkσ⟩ := coloring_lemma_5_1 hq32 (by omega : 1 ≤ n_len * 4) M.pSeed M.hpSeed
    (fun x s => M.C (eSlotRaw.symm x) s i ℓ)
  refine ⟨k, σ, le_trans hkσ (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hη_eq : (∑ x : Fin (n_len * 4) → Fin P.q, ∑ x' : Fin (n_len * 4) → Fin P.q,
      ∑ s1 : M.Seed, ∑ s2 : M.Seed, (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) *
        (∏ j : Fin (n_len * 4), if x' j = x j then (0 : ℝ) else 1 / ((P.q : ℝ) - 1)) *
        M.pSeed s1 * M.pSeed s2 *
        (if M.C (eSlotRaw.symm x) s1 i ℓ = M.C (eSlotRaw.symm x') s2 i ℓ then (1 : ℝ) else 0)) =
      ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, permTestJMask P zAll1 Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
          (if M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
            then (1 : ℝ) else 0) := by
    have hm_sq : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q),
        (∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
          (if M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
            then (1 : ℝ) else 0)) =
        ∑ s1 : M.Seed, ∑ s2 : M.Seed, M.pSeed s1 * M.pSeed s2 *
          (if M.C (Rq r0_q) s1 i ℓ = M.C (Rq r1_q) s2 i ℓ then (1 : ℝ) else 0) := fun Rq => by
      have hpt : ∀ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
          (if M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
            then (1 : ℝ) else 0) =
          ∑ s1 : M.Seed, ∑ s2 : M.Seed, (if sq r0_q = s1 ∧ sq r1_q = s2 then
              ∏ r, M.pSeed (sq r) else 0) *
            (if M.C (Rq r0_q) s1 i ℓ = M.C (Rq r1_q) s2 i ℓ then (1 : ℝ) else 0) := fun sq => by
        rw [Finset.sum_eq_single (sq r0_q)]
        · rw [Finset.sum_eq_single (sq r1_q)]
          · simp
          · intro s2 _ hne; simp [hne.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        · intro s1 _ hne; refine Finset.sum_eq_zero (fun _ _ => by simp [hne.symm])
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl (fun sq _ => hpt sq), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s1 _ => ?_); rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s2 _ => ?_); rw [← Finset.sum_mul]; congr 1
      have hps : ∀ sq : Fin P.q → M.Seed,
          (if sq r0_q = s1 ∧ sq r1_q = s2 then ∏ r, M.pSeed (sq r) else 0) =
          ∏ r : Fin P.q, if r = r0_q then (if sq r = s1 then M.pSeed s1 else 0)
            else if r = r1_q then (if sq r = s2 then M.pSeed s2 else 0)
            else M.pSeed (sq r) := fun sq => by
        by_cases h01 : sq r0_q = s1 ∧ sq r1_q = s2
        · rw [p4c_ite_true_eq _ _ h01]; refine Finset.prod_congr rfl (fun r _ => ?_)
          by_cases hr0 : r = r0_q
          · subst hr0; rw [p4c_ite_true_eq _ _ rfl, p4c_ite_true_eq _ _ h01.1, h01.1]
          · rw [p4c_ite_false_eq _ _ hr0]
            by_cases hr1 : r = r1_q
            · subst hr1; rw [p4c_ite_true_eq _ _ rfl, p4c_ite_true_eq _ _ h01.2, h01.2]
            · rw [p4c_ite_false_eq _ _ hr1]
        · rw [p4c_ite_false_eq _ _ h01]; by_cases h0 : sq r0_q = s1
          · have h1 : sq r1_q ≠ s2 := fun h => h01 ⟨h0, h⟩
            symm; exact Finset.prod_eq_zero (Finset.mem_univ r1_q) (by simp [hne01_q.symm, h1])
          · symm; exact Finset.prod_eq_zero (Finset.mem_univ r0_q) (by simp [h0])
      let F_seed : Fin P.q → M.Seed → ℝ := fun r sr =>
        if r = r0_q then (if sr = s1 then M.pSeed s1 else 0)
        else if r = r1_q then (if sr = s2 then M.pSeed s2 else 0) else M.pSeed sr
      rw [Finset.sum_congr rfl (fun sq _ => hps sq)]
      change (∑ sq : Fin P.q → M.Seed, ∏ r : Fin P.q, F_seed r (sq r)) = M.pSeed s1 * M.pSeed s2
      rw [← Fintype.prod_sum F_seed]
      have hfac : ∀ r : Fin P.q, (∑ sr : M.Seed, if r = r0_q then
          (if sr = s1 then M.pSeed s1 else 0) else if r = r1_q then
          (if sr = s2 then M.pSeed s2 else 0) else M.pSeed sr) =
          if r = r0_q then M.pSeed s1 else if r = r1_q then M.pSeed s2 else 1 := fun r => by
        by_cases h0 : r = r0_q
        · simp [h0]
        · by_cases h1 : r = r1_q
          · simp [h1]
          · simp [h0, h1, M.hpSeed.2]
      dsimp only [F_seed]; simp_rw [hfac]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0_q)]
      rw [p4c_ite_true_eq _ _ rfl]
      have hm1 : r1_q ∈ Finset.univ.erase r0_q := Finset.mem_erase.mpr
        ⟨hne01_q.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase r0_q) _ hm1]
      rw [p4c_ite_false_eq _ _ hne01_q.symm, p4c_ite_true_eq _ _ rfl]
      have hr1 : ∏ r ∈ (Finset.univ.erase r0_q).erase r1_q, (if r = r0_q then M.pSeed s1
          else if r = r1_q then M.pSeed s2 else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one (fun r hr => by
          have hr1 := Finset.mem_erase.mp hr; have hr0 := Finset.mem_erase.mp hr1.2
          simp [hr0.1, hr1.1])
      rw [hr1, mul_one]
    conv_rhs => rw [Finset.sum_congr rfl (fun Rq _ =>
      congrArg (permTestJMask P zAll1 Rq * ·) (hm_sq Rq))]
    have hpt_Rq : ∀ Rq, permTestJMask P zAll1 Rq * ∑ s1 : M.Seed, ∑ s2 : M.Seed,
        M.pSeed s1 * M.pSeed s2 *
          (if M.C (Rq r0_q) s1 i ℓ = M.C (Rq r1_q) s2 i ℓ then (1 : ℝ) else 0) =
        ∑ x : Fin (n_len * 4) → Fin P.q, ∑ x' : Fin (n_len * 4) → Fin P.q,
          (permTestJMask P zAll1 Rq *
            (if eSlotRaw (Rq r0_q) = x ∧ eSlotRaw (Rq r1_q) = x' then (1 : ℝ) else 0)) *
          ∑ s1 : M.Seed, ∑ s2 : M.Seed, M.pSeed s1 * M.pSeed s2 *
            (if M.C (eSlotRaw.symm x) s1 i ℓ = M.C (eSlotRaw.symm x') s2 i ℓ
              then (1 : ℝ) else 0) := fun Rq => by
      rw [Finset.sum_eq_single (eSlotRaw (Rq r0_q))]
      · rw [Finset.sum_eq_single (eSlotRaw (Rq r1_q))]
        · simp [eSlotRaw.symm_apply_apply]
        · intro x' _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro x _ hne; refine Finset.sum_eq_zero (fun _ _ => by simp [hne.symm])
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl (fun Rq _ => hpt_Rq Rq)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_); conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [← Finset.sum_mul, hJlat_pair x x', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hη_eq]; refine Finset.sum_le_sum (fun Rq _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun sq _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg (fun r _ => M.hpSeed.1 _)))) (hzAll1_valid.1.1 Rq))
  by_cases hcol : M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
  · simp only [hcol, ↓reduceIte]
    have hnl : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false := by
      unfold isLatinTuple; rw [decide_eq_false_iff_not]; intro hsurj
      have hbij : Function.Bijective (fun r => M.C (Rq r) (sq r) i ℓ) :=
        (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩
      exact hne01_q (hbij.1 hcol)
    simp [hnl]
  · rw [p4c_ite_false_eq _ _ hcol]; split_ifs <;> norm_num

private lemma permTest_aux_M1_probe (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q)
    (n_len : ℕ) (M : ForcedCenterModel T P n_len) (e0 : ℝ) (he0_nn : 0 ≤ e0)
    (hM_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len M J ≤ (n_len : ℝ) * e0)
    (k1 : Fin n_len → Fin P.lSig → Fin (n_len * 4))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (hkσ1 : ∀ i ℓ,
      ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
        (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
          (if M.C ((rawSlotFlatEquiv P.q n_len).symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ))
            then (1 : ℝ) else 0) ≤
      (100000 * (P.q : ℝ) ^ 2) *
        (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
          permTestJMask P (fun _ _ => true) Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
              then (1 : ℝ) else 0)))
    (hM_nonLat_sum : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
      ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
        permTestJMask P (fun _ _ => true) Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
          (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
            then (1 : ℝ) else 0)) ≤ (n_len : ℝ) * e0)
    (mCoeff m1 : ℕ) (hmCoeff_ge1 : (1 : ℝ) ≤ (mCoeff : ℝ))
    (hm1_def : m1 = mCoeff + 2 * P.B * P.q * (100000 * P.q ^ 2) * 4 * P.q * mCoeff)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ) (hJ : IsValidProbeRawJoint P n_len J) :
    let p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4 := fun i ℓ =>
      (⟨(k1 i ℓ).1 / 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (k1 i ℓ).2 (Nat.mul_comm _ _))⟩,
       ⟨(k1 i ℓ).1 % 4, Nat.mod_lt _ (by omega)⟩)
    probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
      fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)⟩ J ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := by
  classical
  intro p1
  let eSlotRaw : (Fin n_len → Fin 4 → Fin P.q) ≃ (Fin (n_len * 4) → Fin P.q) :=
    rawSlotFlatEquiv P.q n_len
  let zAll1 : Fin n_len → Fin 4 → Bool := fun _ _ => true
  let C1 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)
  let M1 : ForcedCenterModel T P n_len := ⟨Unit, ptUnitDist, ptHUnit, C1⟩
  have hswap_same := @permTest_swap_same T P hm hn hr n_len
  have hkσ1 : ∀ i ℓ,
      ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
        (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
          (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ)) then (1 : ℝ) else 0) ≤
      (100000 * (P.q : ℝ) ^ 2) *
        (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, permTestJMask P zAll1 Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
              then (1 : ℝ) else 0)) := hkσ1
  have hM_nonLat_sum : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
      ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, permTestJMask P zAll1 Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
          (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
            then (1 : ℝ) else 0)) ≤ (n_len : ℝ) * e0 := hM_nonLat_sum
  let C1_M : (Fin n_len → Fin 4 → Fin P.q) → M.Seed → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => C1 R Unit.unit i ℓ
  let M1_M : ForcedCenterModel T P n_len := ⟨M.Seed, M.pSeed, M.hpSeed, C1_M⟩
  have heq_M1 : probeEq44LHS T P n_len M1 J = probeEq44LHS T P n_len M1_M J := by
    unfold probeEq44LHS
    refine Finset.sum_congr rfl (fun Rq _ => congrArg (J Rq * ·) ?_)
    conv_lhs =>
      dsimp only [M1, C1]
      rw [(Finset.sum_mul _ _ _).symm,
        (prod_pi_isProbDist (fun _ => Unit) (fun _ => ptUnitDist) (fun _ => ptHUnit)).2,
        one_mul]
    conv_rhs =>
      dsimp only [M1_M, C1_M]
      rw [(Finset.sum_mul _ _ _).symm,
        (prod_pi_isProbDist (fun _ => M.Seed) (fun _ => M.pSeed) (fun _ => M.hpSeed)).2,
        one_mul]
  rw [heq_M1]
  have hsw := hswap_same M.pSeed M.hpSeed M.C C1_M J hJ
  have herr_sum : (∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : M.Seed,
      (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
        (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
      (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0) := by
    have h1 : ∀ i : Fin n_len, ∀ R s,
        (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0) ≤
        ∑ ℓ : Fin P.lSig, if M.C R s i ℓ ≠ C1_M R s i ℓ then (1 : ℝ) else 0 := fun i R s => by
      split_ifs with hne
      · have hex : ∃ ℓ0, M.C R s i ℓ0 ≠ C1_M R s i ℓ0 := by
          by_contra hall; apply hne; funext ℓ; by_contra h1; exact hall ⟨ℓ, h1⟩
        obtain ⟨ℓ0, hℓ0⟩ := hex
        have hle_single := Finset.single_le_sum
          (f := fun ℓ : Fin P.lSig => if M.C R s i ℓ ≠ C1_M R s i ℓ then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ0)
        rw [p4c_ite_true_eq _ _ hℓ0] at hle_single
        exact hle_single
      · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hle_sum : (∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : M.Seed,
        (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
          (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
        ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
          (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
            (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ)) then (1 : ℝ) else 0) := by
      have hpt_i : ∀ i : Fin n_len, (∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : M.Seed,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
            (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
          ∑ ℓ : Fin P.lSig, ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
            (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
              (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ)) then (1 : ℝ) else 0) := by
        intro i
        have hle' : (∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : M.Seed,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
              (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
            ∑ R, ∑ s, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
              ∑ ℓ : Fin P.lSig, if M.C R s i ℓ ≠ C1_M R s i ℓ then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun R _ => Finset.sum_le_sum (fun s _ =>
            mul_le_mul_of_nonneg_left (h1 i R s) (mul_nonneg (by positivity) (M.hpSeed.1 s))))
        refine le_trans hle' (le_of_eq ?_)
        simp_rw [Finset.mul_sum]
        have hswap_Rs : ∀ R : Fin n_len → Fin 4 → Fin P.q,
            (∑ s : M.Seed, ∑ ℓ : Fin P.lSig, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              M.pSeed s * (if M.C R s i ℓ ≠ C1_M R s i ℓ then (1 : ℝ) else 0)) =
            ∑ ℓ : Fin P.lSig, ∑ s : M.Seed, (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) *
              M.pSeed s *
                  (if M.C R s i ℓ ≠ σ1 i ℓ (eSlotRaw R (k1 i ℓ)) then (1 : ℝ) else 0) := by
          intro R; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ =>
            Finset.sum_congr rfl (fun s _ => ?_))
          have hk_eq : (eSlotRaw R) (k1 i ℓ) = R (p1 i ℓ).1 (p1 i ℓ).2 := rfl
          have hpow_eq : (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) =
              (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, one_div, Nat.cast_pow]
          dsimp only [C1_M, C1]
          rw [hpow_eq]; simp only [← hk_eq]
        simp_rw [hswap_Rs]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        rw [← Equiv.sum_comp eSlotRaw.symm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => by
          rw [eSlotRaw.apply_symm_apply]))
      exact Finset.sum_le_sum (fun i _ => hpt_i i)
    have hcol_sum : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, ∑ x : Fin (n_len * 4) → Fin P.q,
        ∑ s : M.Seed, (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
          (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ)) then (1 : ℝ) else 0)) ≤
        (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0) := by
      calc
        _ ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (100000 * (P.q : ℝ) ^ 2) *
              (∑ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                  then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun ℓ _ => hkσ1 i ℓ))
        _ = (100000 * (P.q : ℝ) ^ 2) * ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              ∑ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                  then (1 : ℝ) else 0) := by
            rw [Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm), ← Finset.mul_sum]
        _ ≤ (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0) :=
            mul_le_mul_of_nonneg_left hM_nonLat_sum (by positivity)
    exact le_trans hle_sum hcol_sum
  have hm1_eq : (m1 : ℝ) = (mCoeff : ℝ) +
      2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) * 4 * (P.q : ℝ) * (mCoeff : ℝ) := by
    rw [hm1_def]; push_cast; ring
  have h1_le : (1 : ℝ) ≤ 4 * (P.q : ℝ) * (mCoeff : ℝ) := by
    have hq_ge1 : (1 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (4 * (P.q : ℝ)) * (mCoeff : ℝ) :=
          mul_le_mul (by linarith) hmCoeff_ge1 (by positivity) (by positivity)
  have hmain : probeEq44LHS T P n_len M J +
      2 * (P.B : ℝ) * (P.q : ℝ) * ((100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0)) ≤
      (n_len : ℝ) * (m1 : ℝ) * e0 := by
    have hM := hM_probe J hJ
    have h1 : (n_len : ℝ) * e0 ≤ (n_len : ℝ) * (mCoeff : ℝ) * e0 := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmCoeff_ge1 (Nat.cast_nonneg n_len)) he0_nn
      rw [mul_one] at hmul
      exact hmul
    have h2 : 2 * (P.B : ℝ) * (P.q : ℝ) * ((100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0)) ≤
        (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) *
          4 * (P.q : ℝ) * (mCoeff : ℝ)) * e0 := by
      have hnn : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) *
          e0) :=
        by positivity
      have h3 := mul_le_mul_of_nonneg_left h1_le hnn
      rw [mul_one] at h3
      linarith [h3, show 2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) *
          ((n_len : ℝ) * e0) * (4 * (P.q : ℝ) * (mCoeff : ℝ)) =
          (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) *
          4 * (P.q : ℝ) * (mCoeff : ℝ)) * e0 by ring]
    have hrhs : (n_len : ℝ) * (m1 : ℝ) * e0 = (n_len : ℝ) * (mCoeff : ℝ) * e0 +
        (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) *
          4 * (P.q : ℝ) * (mCoeff : ℝ)) * e0 := by
      rw [hm1_eq]; ring
    linarith
  have hsw' : probeEq44LHS T P n_len M1_M J ≤ probeEq44LHS T P n_len M J +
      2 * (P.B : ℝ) * (P.q : ℝ) * (∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q,
        ∑ s : M.Seed, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
          (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) := by
    have hM_eta : (⟨M.Seed, M.pSeed, M.hpSeed, M.C⟩ : ForcedCenterModel T P n_len) = M := by
      cases M; rfl
    simpa [hM_eta] using hsw
  exact le_trans hsw' (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_sum
    (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ)))) hmain)
-- Shared helper for deterministic permutation center families `C R _ i ℓ = σ i ℓ (R (p i ℓ).1
-- (p i ℓ).2)`

private lemma permTest_aux_Bad_i_card (P : CompilerParams) {n_len : ℕ}
    (p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4) (r0 : Fin 4) :
    let L_load := ptLLoad P p1
    let T_target := ptTTarget P
    let B1 : Finset (Fin n_len) := Finset.univ.filter (fun j => L_load r0 j < T_target r0)
    let Bad_i : Finset (Fin n_len) := Finset.univ.filter (fun i =>
      i ∈ B1 ∨ ∃ ℓ : Fin P.lSig, (p1 i ℓ).2 = r0 ∧ (p1 i ℓ).1 ∈ B1)
    B1.card ≤ (∑ j : Fin n_len, (T_target r0 - L_load r0 j)) ∧
    Bad_i.card ≤ P.lSig * P.Gprod * ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
  intro L_load T_target B1 Bad_i
  have hT_le_G : ∀ r : Fin 4, T_target r < P.Gprod := fun r => by
    have h1 : T_target r ≤ ∑ ℓ ∈ Finset.range P.lSig, 2 ^ ℓ := by
      dsimp [T_target, ptTTarget]
      calc (∑ ℓ : Fin P.lSig, if sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0)
          ≤ ∑ ℓ : Fin P.lSig, (2 ^ ℓ.1 : ℕ) :=
              Finset.sum_le_sum (fun ℓ _ => by
                unfold CompilerParams.wSig; by_cases h : sigRawSlot P ℓ = r
                · rw [p4c_ite_true_eq _ _ h]
                · rw [p4c_ite_false_eq _ _ h]; exact Nat.zero_le _)
        _ = ∑ ℓ ∈ Finset.range P.lSig, 2 ^ ℓ :=
              Fin.sum_univ_eq_sum_range (fun k : ℕ => 2 ^ k) P.lSig
    have hgeom : ∑ ℓ ∈ Finset.range P.lSig, 2 ^ ℓ = 2 ^ P.lSig - 1 := by
      clear h1
      induction P.lSig with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, Nat.pow_succ]
        have := Nat.one_le_two_pow (n := n)
        omega
    have hG_ge : 2 ^ P.lSig ≤ P.Gprod := by
      unfold CompilerParams.Gprod CompilerParams.wSig
      clear h1 hgeom
      have hpow : ∀ n : ℕ, 2 ^ n ≤ ∏ ℓ ∈ Finset.range n, (1 + 2 ^ ℓ) := fun n => by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, pow_succ]
          have h1 : 2 ≤ 1 + 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
          nlinarith
      exact hpow P.lSig
    have hpow1 : 1 ≤ 2 ^ P.lSig := Nat.one_le_two_pow
    omega
  have hB1_card : B1.card ≤ ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
    calc
      B1.card = ∑ _j ∈ B1, 1 := by simp
      _ ≤ ∑ j ∈ B1, (T_target r0 - L_load r0 j) := Finset.sum_le_sum (fun j hj => by
          have := (Finset.mem_filter.mp hj).2; omega)
      _ ≤ ∑ j : Fin n_len, (T_target r0 - L_load r0 j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
              Nat.zero_le _)
  have hBad_card : Bad_i.card ≤ P.lSig * P.Gprod *
      ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
    let Bad_src := Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
      (p1 iℓ.1 iℓ.2).2 = r0 ∧ (p1 iℓ.1 iℓ.2).1 ∈ B1)
    have hsub : Bad_i ⊆ B1 ∪ Bad_src.image Prod.fst := by
      intro i hi; rcases (Finset.mem_filter.mp hi).2 with h1 | ⟨ℓ, h2, h3⟩
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3⟩, rfl⟩)
    have hsrc_card : Bad_src.card ≤ B1.card * (P.Gprod - 1) := by
      calc
        Bad_src.card ≤ ∑ iℓ ∈ Bad_src, CompilerParams.wSig iℓ.2.1 := by
            calc Bad_src.card = ∑ _iℓ ∈ Bad_src, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum (fun _ _ => by
                  unfold CompilerParams.wSig; exact Nat.one_le_two_pow)
        _ = ∑ j ∈ B1, ∑ iℓ ∈ Bad_src.filter (fun x => (p1 x.1 x.2).1 = j),
              CompilerParams.wSig iℓ.2.1 := by
            rw [← Finset.sum_biUnion (fun j1 _ j2 _ hne => by
              dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
            congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hx; exact ⟨(p1 x.1 x.2).1, (Finset.mem_filter.mp hx).2.2, hx, rfl⟩
            · rintro ⟨_, _, hx, _⟩; exact hx
        _ ≤ ∑ j ∈ B1, (T_target r0 - 1) := Finset.sum_le_sum (fun j hj => by
            have hlt : L_load r0 j < T_target r0 := (Finset.mem_filter.mp hj).2
            have hleL : (∑ iℓ ∈ Bad_src.filter (fun x => (p1 x.1 x.2).1 = j),
                CompilerParams.wSig iℓ.2.1) ≤ L_load r0 j := by
              have hpart : (∑ iℓ ∈ Bad_src.filter (fun x => (p1 x.1 x.2).1 = j),
                  CompilerParams.wSig iℓ.2.1) ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                  if p1 i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0 := by
                rw [← Fintype.sum_prod_type (f := fun iℓ : Fin n_len × Fin P.lSig =>
                  if p1 iℓ.1 iℓ.2 = (j, r0) then CompilerParams.wSig iℓ.2.1 else 0)]
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _) |>.trans' (le_of_eq (Finset.sum_congr rfl
                  (fun x hx => by
                    have hxf := (Finset.mem_filter.mp hx).1
                    have hr := (Finset.mem_filter.mp hxf).2.1
                    have hjx := (Finset.mem_filter.mp hx).2
                    have heq : p1 x.1 x.2 = (j, r0) := Prod.ext hjx hr
                    rw [p4c_ite_true_eq _ _ heq])))
              exact hpart
            omega)
        _ ≤ B1.card * (P.Gprod - 1) := by
            have hT := hT_le_G r0
            calc
              ∑ _j ∈ B1, (T_target r0 - 1) = B1.card * (T_target r0 - 1) := by simp
              _ ≤ B1.card * (P.Gprod - 1) := Nat.mul_le_mul_left _ (by omega)
    have hl1 : 1 ≤ P.lSig := P.lSig_pos
    have hG1 : 1 ≤ P.Gprod := P.Gprod_pos
    calc
      Bad_i.card ≤ (B1 ∪ Bad_src.image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ B1.card + (Bad_src.image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ B1.card + Bad_src.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ B1.card + B1.card * (P.Gprod - 1) := Nat.add_le_add_left hsrc_card _
      _ = B1.card * P.Gprod := by
          have h1 : B1.card + B1.card * (P.Gprod - 1) = B1.card * (1 + (P.Gprod -
              1)) := by ring
          rw [h1, show 1 + (P.Gprod - 1) = P.Gprod from by omega]
      _ ≤ P.lSig * P.Gprod * ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
          calc B1.card * P.Gprod = P.Gprod * B1.card := Nat.mul_comm _ _
            _ ≤ (P.lSig * P.Gprod) * B1.card :=
                Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left P.Gprod hl1)
            _ ≤ P.lSig * P.Gprod * ∑ j : Fin n_len, (T_target r0 - L_load r0 j) :=
                Nat.mul_le_mul_left _ hB1_card
  exact ⟨hB1_card, hBad_card⟩

private lemma permTest_aux_Jmask_slot_nz (P : CompilerParams) {n_len : ℕ}
    (z : Fin n_len → Fin 4 → Bool) (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P z Rq ≠ 0) (i : Fin n_len) (s : Fin 4) :
    maskSlotDist P.q (z i s) (fun r => Rq r i s) ≠ 0 := by
  intro h0; apply hJnz; unfold permTestJMask
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ s) h0)

private lemma permTest_aux_Pplus_psi_nonneg (T : PermTest) (P : CompilerParams)
    (_hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (_hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q)) (r0 : Fin 4)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P (fun j r => decide (r = r0 ∧ ptLLoad P p1 r0 j < ptTTarget P r0))
      Rq ≠ 0)
    (i : Fin n_len)
    (hi : i ∉ Finset.univ.filter (fun i : Fin n_len =>
      i ∈ Finset.univ.filter (fun j => ptLLoad P p1 r0 j < ptTTarget P r0) ∨
      ∃ ℓ : Fin P.lSig, (p1 i ℓ).2 = r0 ∧
        (p1 i ℓ).1 ∈ Finset.univ.filter (fun j => ptLLoad P p1 r0 j < ptTTarget P r0)))
    (η : ProbeNoiseSpace P) :
    0 ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
      (fun ℓ r => σ1 i ℓ (Rq r (p1 i ℓ).1 (p1 i ℓ).2)) η) : ℝ) := by
  classical
  have hnear_PL := permTest_near_PL P hq
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  let z_r0 : Fin n_len → Fin 4 → Bool :=
    fun j r => decide (r = r0 ∧ ptLLoad P p1 r0 j < ptTTarget P r0)
  have hz_valid := permTestJMask_valid P z_r0
  let B1 : Finset (Fin n_len) :=
    Finset.univ.filter (fun j => ptLLoad P p1 r0 j < ptTTarget P r0)
  have hiB : i ∉ B1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
  have hiS : ∀ ℓ : Fin P.lSig, ¬ ((p1 i ℓ).2 = r0 ∧ (p1 i ℓ).1 ∈ B1) := fun ℓ h =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ℓ, h⟩⟩)
  have hz_raw0 : ∀ s : Fin 4, z_r0 i s = false := fun s => by
    change decide (s = r0 ∧ ptLLoad P p1 r0 i < ptTTarget P r0) = false
    rw [decide_eq_false_iff_not]; intro h
    exact hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
  have hz_sig0 : ∀ ℓ : Fin P.lSig, z_r0 (p1 i ℓ).1 (p1 i ℓ).2 = false := fun ℓ => by
    change decide ((p1 i ℓ).2 = r0 ∧ ptLLoad P p1 r0 (p1 i ℓ).1 < ptTTarget P r0) = false
    rw [decide_eq_false_iff_not]; intro h
    exact hiS ℓ ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
  let xs := probeNoiseTuple P (fun r => Rq r i)
    (fun ℓ r => σ1 i ℓ (Rq r (p1 i ℓ).1 (p1 i ℓ).2)) η
  have hnear : ∀ ℓ : Fin P.lSig,
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
      F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 0 := fun ℓ => by
    have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
        applyDisjointErr (fun r => σ1 i ℓ (Rq r (p1 i ℓ).1 (p1 i ℓ).2)) (η.1 ℓ) := by
      funext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
    have hdet := hdet_sig_eval p1 σ1 z_r0 Rq hJnz i ℓ
    rw [hsig_eq]
    have hpl := hnear_PL _ (η.1 ℓ) hdet.1
    rw [hdet.2.1, hz_sig0 ℓ] at hpl
    exact ⟨hpl.1, by rw [p4c_ite_false_eq _ _ Bool.false_ne_true] at hpl; exact hpl.2⟩
  have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
    rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
  have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
    intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
  have hpure3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = true := by
    rw [hraw_eq 3]
    have h3 := (maskSlotDist_props hq (z_r0 i 3)).2.2 (fun r => Rq r i 3)
      (permTest_aux_Jmask_slot_nz P z_r0 Rq hJnz i 3)
    rw [hz_raw0 3] at h3; exact h3
  have hzR0 : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)) =
      fun _ => 0 := by
    funext k; rw [hraw_eq]
    have hk := (maskSlotDist_props hq (z_r0 i ⟨k.1, by omega⟩)).2.2
      (fun r => Rq r i ⟨k.1, by omega⟩)
      (permTest_aux_Jmask_slot_nz P z_r0 Rq hJnz i ⟨k.1, by omega⟩)
    rw [hz_raw0 _] at hk
    exact ((V_empQ_pure_latin_and_err hq32 _).1 hk).2.2
  have hzS0 : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
      F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
        by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
      fun _ => 0 := funext (fun ℓ => (hnear _).2)
  have hmIdx0 : F_empQ P.q (fun r => mainSig P (xs r).1
      ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 0 := (hnear _).2
  have hne01 : (0 : ℚ) ≠ 1 := by norm_num
  change 0 ≤ (probePsiQ T P xs : ℝ)
  unfold probePsiQ
  simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpure3, hmIdx0,
    hzR0, hzS0, hne01]
  have hinf_ge : ∀ j : Fin (9 ^ P.mWords), (0 : ℚ) ≤
      psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
        (fun _ => 0) (fun _ => 0) := fun j =>
    psiPolyQ_const_nonneg P.mWords P.nOps (opRelList T) (wordNameIdx T)
      T.accept j.1 (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
      (fun r _ => hn ▸ wordNameIdx_lt T r) 0 (fun _ => 0) (fun _ => 0)
      (fun _ => rfl) (fun _ => rfl)
  exact_mod_cast Finset.le_inf' _ _ (fun j _ => hinf_ge j)

private lemma permTest_aux_Pplus_pt (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q)) (r0 : Fin 4)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P (fun j r => decide (r = r0 ∧ ptLLoad P p1 r0 j < ptTTarget P r0))
      Rq ≠ 0) :
    let L_load := ptLLoad P p1
    let T_target := ptTTarget P
    let B1 : Finset (Fin n_len) := Finset.univ.filter (fun j => L_load r0 j < T_target r0)
    let Bad_i : Finset (Fin n_len) := Finset.univ.filter (fun i =>
      i ∈ B1 ∨ ∃ ℓ : Fin P.lSig, (p1 i ℓ).2 = r0 ∧ (p1 i ℓ).1 ∈ B1)
    ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
      (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) ≤
    ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
      ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
        (fun ℓ r => σ1 i ℓ (Rq r (p1 i ℓ).1 (p1 i ℓ).2)) η) : ℝ) -
        ((P.B : ℝ) + permTestDs P)) := by
  classical
  intro L_load T_target B1 Bad_i
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hnear_PL := permTest_near_PL P hq
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  let z_r0 : Fin n_len → Fin 4 → Bool := fun j r => decide (r = r0 ∧ L_load r0 j < T_target r0)
  have hz_valid := permTestJMask_valid P z_r0
  have hJnz : permTestJMask P z_r0 Rq ≠ 0 := hJnz
  let C1 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)
  have hraw_v : ∀ i (s : Fin 4),
      isPureTuple P.q hq (fun r => Rq r i s) = true ∨
      isLatinTuple P.q (fun r => Rq r i s) = true := hz_valid.2.2 Rq hJnz
  have hsig_tot : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr (fun r => C1 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
       (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) =
      (64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
    have hpt_il : ∀ i ℓ, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (fun r => C1 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) =
        64 * (CompilerParams.wSig ℓ.1 : ℝ) *
          ((if z_r0 i (sigRawSlot P ℓ) then (1 : ℝ) else 0) -
            (if z_r0 (p1 i ℓ).1 (p1 i ℓ).2 then (1 : ℝ) else 0)) := fun i ℓ =>
      (hdet_sig_eval p1 σ1 z_r0 Rq hJnz i ℓ).2.2
    have hsub_pt : ∀ i ℓ, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (fun r => C1 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) =
        64 * ((CompilerParams.wSig ℓ.1 : ℝ) *
          (if z_r0 i (sigRawSlot P ℓ) then (1 : ℝ) else 0)) -
        64 * ((CompilerParams.wSig ℓ.1 : ℝ) *
          (if z_r0 (p1 i ℓ).1 (p1 i ℓ).2 then (1 : ℝ) else 0)) := fun i ℓ => by
      rw [hpt_il i ℓ]; ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => hsub_pt i ℓ))]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← mul_sub]
    have hA : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (CompilerParams.wSig ℓ.1 : ℝ) *
        (if z_r0 i (sigRawSlot P ℓ) then (1 : ℝ) else 0)) =
        ∑ j : Fin n_len, (T_target r0 : ℝ) * (if L_load r0 j <
            T_target r0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hT_eq : (T_target r0 : ℝ) =
          ∑ ℓ : Fin P.lSig, if sigRawSlot P ℓ = r0
            then (CompilerParams.wSig ℓ.1 : ℝ) else 0 := by
        dsimp [T_target, ptTTarget]; push_cast; rfl
      rw [hT_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      dsimp [z_r0]
      by_cases hs : sigRawSlot P ℓ = r0
      · rw [p4c_ite_true_eq _ _ hs]
        by_cases hlt : L_load r0 j < T_target r0
        · have hz : decide (sigRawSlot P ℓ = r0 ∧ L_load r0 j < T_target r0) = true :=
            decide_eq_true ⟨hs, hlt⟩
          rw [p4c_ite_true_eq _ _ hlt, p4c_ite_true_eq _ _ hz, mul_one]
        · have hz : decide (sigRawSlot P ℓ = r0 ∧ L_load r0 j < T_target r0) ≠ true :=
            mt of_decide_eq_true (fun h => hlt h.2)
          rw [p4c_ite_false_eq _ _ hlt, p4c_ite_false_eq _ _ hz, mul_zero]
      · have hz : decide (sigRawSlot P ℓ = r0 ∧ L_load r0 j < T_target r0) ≠ true :=
          mt of_decide_eq_true (fun h => hs h.1)
        rw [p4c_ite_false_eq _ _ hs, p4c_ite_false_eq _ _ hz, mul_zero, zero_mul]
    have hB : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (CompilerParams.wSig ℓ.1 : ℝ) *
        (if z_r0 (p1 i ℓ).1 (p1 i ℓ).2 then (1 : ℝ) else 0)) =
        ∑ j : Fin n_len, (L_load r0 j : ℝ) * (if L_load r0 j <
            T_target r0 then (1 : ℝ) else 0) := by
      have hpt_j : ∀ j : Fin n_len, (L_load r0 j : ℝ) *
          (if L_load r0 j < T_target r0 then (1 : ℝ) else 0) =
          ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (CompilerParams.wSig ℓ.1 : ℝ) *
            (if (p1 i ℓ).1 = j ∧
                z_r0 (p1 i ℓ).1 (p1 i ℓ).2 then (1 : ℝ) else 0) := fun j => by
        have hL_eq : (L_load r0 j : ℝ) = ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if p1 i ℓ = (j, r0) then (CompilerParams.wSig ℓ.1 : ℝ) else 0 := by
          dsimp [L_load, ptLLoad]; push_cast; rfl
        rw [hL_eq, Finset.sum_mul]; simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => ?_))
        dsimp [z_r0]; by_cases hp : p1 i ℓ = (j, r0)
        · have hp1 : (p1 i ℓ).1 = j := by rw [hp]
          have hp2 : (p1 i ℓ).2 = r0 := by rw [hp]
          rw [p4c_ite_true_eq _ _ hp]
          by_cases hlt : L_load r0 j < T_target r0
          · have hlt' : L_load r0 (p1 i ℓ).1 < T_target r0 := by rw [hp1]; exact hlt
            have hz : ((p1 i ℓ).1 = j ∧
                decide ((p1 i ℓ).2 = r0 ∧ L_load r0 (p1 i ℓ).1 < T_target r0) = true) :=
              ⟨hp1, decide_eq_true ⟨hp2, hlt'⟩⟩
            rw [p4c_ite_true_eq _ _ hlt, p4c_ite_true_eq _ _ hz, mul_one]
          · have hz : ¬ ((p1 i ℓ).1 = j ∧
                decide ((p1 i ℓ).2 = r0 ∧ L_load r0 (p1 i ℓ).1 < T_target r0) = true) :=
              fun h => hlt (by rw [← hp1]; exact (of_decide_eq_true h.2).2)
            rw [p4c_ite_false_eq _ _ hlt, p4c_ite_false_eq _ _ hz, mul_zero]
        · have hne : ¬ ((p1 i ℓ).1 = j ∧
              decide ((p1 i ℓ).2 = r0 ∧ L_load r0 (p1 i ℓ).1 < T_target r0) = true) :=
            fun h => hp (Prod.ext h.1 (of_decide_eq_true h.2).1)
          rw [p4c_ite_false_eq _ _ hp, p4c_ite_false_eq _ _ hne, zero_mul, mul_zero]
      simp_rw [hpt_j]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_); conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [Finset.sum_eq_single (p1 i ℓ).1]
      · simp
      · intro j _ hne
        have hne' : ¬ ((p1 i ℓ).1 = j ∧ z_r0 (p1 i ℓ).1 (p1 i ℓ).2 = true) :=
          fun h => hne h.1.symm
        rw [p4c_ite_false_eq _ _ hne', mul_zero]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [hA, hB, ← Finset.sum_sub_distrib]
    have hnat : (∑ j : Fin n_len, ((T_target r0 : ℝ) *
        (if L_load r0 j < T_target r0 then (1 : ℝ) else 0) -
        (L_load r0 j : ℝ) * (if L_load r0 j < T_target r0 then (1 : ℝ) else 0))) =
        ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hlt : L_load r0 j < T_target r0
      · simp only [hlt, ↓reduceIte, mul_one]; rw [Nat.cast_sub hlt.le]
      · have h0 : T_target r0 - L_load r0 j = 0 := by omega
        simp [hlt, h0]
    rw [hnat]
  have hpsi_i : ∀ i : Fin n_len, (if i ∈ Bad_i then -(P.K : ℝ) else 0) ≤
      ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
    intro i
    have hpn := (probeNoiseProb_props P (fun r => Rq r i)
      (fun ℓ r => C1 (Rq r) Unit.unit i ℓ)).1
    by_cases hi : i ∈ Bad_i
    · simp only [hi, ↓reduceIte]
      calc -(P.K : ℝ) = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (-(P.K : ℝ)) := by
            rw [← Finset.sum_mul, hpn.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (by
            have := abs_probePsiQ_le_K T P hm hn hr
              (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) η)
            exact_mod_cast (abs_le.mp this).1) (hpn.1 η))
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_nonneg (fun η _ => mul_nonneg (hpn.1 η)
        (permTest_aux_Pplus_psi_nonneg T P hm hn hr hq hq32 n_len p1 σ1 r0 Rq hJnz i hi η))
  have hprob_sum : ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
      ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
        (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) =
      (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr
            (fun r => C1 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) -
          permTestDeltaL P ℓ)) +
      (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
    have hpt_sum : ∀ i : Fin n_len,
        (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
        (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr
              (fun r => C1 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
            (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
        (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) η) : ℝ) := fun i =>
      (probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
        (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) (hraw_v i)).2.1
    rw [Finset.sum_congr rfl (fun i _ => hpt_sum i), Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpsi_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n_len)))
    (fun i _ => hpsi_i i)
  have hpsi_bad : ∑ i : Fin n_len, (if i ∈ Bad_i then -(P.K : ℝ) else 0) =
      -(P.K : ℝ) * (Bad_i.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hprob_sum, hsig_tot]; rw [hpsi_bad] at hpsi_sum
  have hm_eps := mul_le_mul_of_nonneg_left hpsi_sum heps_pos.le
  have hrew : -((P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) =
      (P.eps : ℝ) * (-(P.K : ℝ) * (Bad_i.card : ℝ)) := by ring
  linarith [hm_eps, hrew]

private lemma permTest_aux_Pplus_bnd (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len m1 : ℕ) (e0 : ℝ) (he0_nn : 0 ≤ e0)
    (p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (hM1_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)⟩ J ≤
        (n_len : ℝ) * (m1 : ℝ) * e0) :
    ((∑ r : Fin 4, ∑ j : Fin n_len, (ptTTarget P r - ptLLoad P p1 r j) : ℕ) : ℝ) ≤
      8 * (P.q : ℝ) * ((n_len : ℝ) * (m1 : ℝ) * e0) := by
  classical
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
  have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
    unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
  let L_load := ptLLoad P p1
  let T_target := ptTTarget P
  let P_plus : ℕ := ∑ r : Fin 4, ∑ j : Fin n_len, (T_target r - L_load r j)
  let C1 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)
  let M1 : ForcedCenterModel T P n_len := ⟨Unit, ptUnitDist, ptHUnit, C1⟩
  have hM1_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len M1 J ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := hM1_probe
  have hr0_bnd : ∀ r0 : Fin 4,
      (32 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) ≤
        (n_len : ℝ) * (m1 : ℝ) * e0 := fun r0 => by
    let z_r0 : Fin n_len → Fin 4 → Bool := fun j r => decide (r = r0 ∧ L_load r0 j <
        T_target r0)
    have hz_valid := permTestJMask_valid P z_r0
    have hM1_r0 := hM1_probe (permTestJMask P z_r0) hz_valid
    let B1 : Finset (Fin n_len) := Finset.univ.filter (fun j => L_load r0 j < T_target r0)
    let Bad_i : Finset (Fin n_len) := Finset.univ.filter (fun i =>
      i ∈ B1 ∨ ∃ ℓ : Fin P.lSig, (p1 i ℓ).2 = r0 ∧ (p1 i ℓ).1 ∈ B1)
    have hBad_card := (permTest_aux_Bad_i_card P p1 r0).2
    have hpt_z : ∀ Rq (hJnz : permTestJMask P z_r0 Rq ≠ 0),
        ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
          (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) ≤
        ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C1 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) :=
      fun Rq hJnz => permTest_aux_Pplus_pt T P hm hn hr hq hq32 n_len p1 σ1 r0 Rq hJnz
    have havg : ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
        (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := by
      have h1 : ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
          (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) =
          ∑ Rq, permTestJMask P z_r0 Rq * ∑ _sq : Fin P.q → Unit, (∏ _r : Fin P.q, (1 : ℝ)) *
            ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
              (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) := by
        have hinner : (∑ _sq : Fin P.q → Unit, (∏ _r : Fin P.q, (1 : ℝ)) *
            ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
              (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ))) =
            ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
              (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) := by
          simp only [Finset.prod_const_one, one_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_unit, one_pow, nsmul_eq_mul, Nat.cast_one]
        simp_rw [hinner]
        rw [← Finset.sum_mul, hz_valid.1.2, one_mul]
      rw [h1]; refine le_trans (Finset.sum_le_sum (fun Rq _ => ?_)) hM1_r0
      by_cases hJnz : permTestJMask P z_r0 Rq = 0
      · simp [hJnz]
      · refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin P.q → Unit))) (fun sq _ => ?_))
          (hz_valid.1.1 Rq)
        have hsq : sq = fun _ => Unit.unit := Subsingleton.elim _ _
        dsimp only [M1, ptUnitDist]; rw [Finset.prod_const_one, one_mul, one_mul, hsq]
        exact hpt_z Rq hJnz
    have heps_prod : (P.eps : ℝ) * (P.K : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) ≤ 32 := by
      have hle1 : (P.K : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) ≤ (P.epsInv : ℝ) := by
        have h1 : P.K * P.lSig * P.Gprod ≤ P.epsInv := by
          unfold CompilerParams.epsInv
          calc P.K * P.lSig * P.Gprod
              = 1 * P.K * P.lSig * P.Gprod := by ring
            _ ≤ (1000 * P.q) * P.K * (P.lSig + 1) * P.Gprod :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul
                  (Nat.mul_le_mul_right _ (by omega)) (by omega))
            _ = 1000 * P.q * P.K * (P.lSig + 1) * P.Gprod := by ring
        exact_mod_cast h1
      have hm1 : (P.eps : ℝ) * ((P.K : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ)) ≤
          (P.eps : ℝ) * (P.epsInv : ℝ) := mul_le_mul_of_nonneg_left hle1 heps_pos.le
      rw [heps_inv] at hm1; linarith
    have hbadR : (Bad_i.card : ℝ) ≤ (P.lSig : ℝ) * (P.Gprod : ℝ) *
        ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by exact_mod_cast hBad_card
    have hpen_le : (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ) ≤
        (32 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
      have h1 : (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ) ≤
          (P.eps : ℝ) * (P.K : ℝ) * ((P.lSig : ℝ) * (P.Gprod : ℝ) *
            ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ)) := by
        rw [mul_assoc (P.eps : ℝ) (P.K : ℝ), mul_assoc (P.eps : ℝ) (P.K : ℝ)]
        exact mul_le_mul_of_nonneg_left hbadR (mul_nonneg heps_pos.le (Nat.cast_nonneg P.K))
      have h2 := mul_le_mul_of_nonneg_right heps_prod (Nat.cast_nonneg
        (∑ j : Fin n_len, (T_target r0 - L_load r0 j)))
      calc (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)
          ≤ (P.eps : ℝ) * (P.K : ℝ) * ((P.lSig : ℝ) * (P.Gprod : ℝ) *
              ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ)) := h1
        _ = (P.eps : ℝ) * (P.K : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) *
              ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by ring
        _ ≤ (32 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := h2
    linarith
  have hsum4 : (P_plus : ℝ) = ∑ r0 : Fin 4,
      ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
    dsimp [P_plus]; push_cast; rfl
  have htot4 : (32 : ℝ) * (P_plus : ℝ) ≤ 4 * ((n_len : ℝ) * (m1 : ℝ) * e0) := by
    rw [hsum4, Finset.mul_sum]; calc
      ∑ r0 : Fin 4, (32 : ℝ) * _ ≤ ∑ _r0 : Fin 4, ((n_len : ℝ) * (m1 : ℝ) * e0) :=
          Finset.sum_le_sum (fun r0 _ => hr0_bnd r0)
      _ = 4 * ((n_len : ℝ) * (m1 : ℝ) * e0) := by simp
  have hq32R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq32
  have hnn : 0 ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := mul_nonneg (by positivity) he0_nn
  have hmulq := mul_le_mul_of_nonneg_right hq32R hnn
  linarith

private lemma permTest_aux_M2_probe (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (n_len : ℕ)
    (p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (hπ_diff : (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
      p1 iℓ.1 iℓ.2 ≠ (π_op iℓ.2 iℓ.1, sigRawSlot P iℓ.2))).card ≤
      P.lSig * P.Gprod * (∑ r : Fin 4, ∑ j : Fin n_len, (ptTTarget P r - ptLLoad P p1 r j)))
    (e0 : ℝ) (m1 m2 : ℕ)
    (hP_plus_bnd : ((∑ r : Fin 4, ∑ j : Fin n_len,
      (ptTTarget P r - ptLLoad P p1 r j) : ℕ) : ℝ) ≤
      8 * (P.q : ℝ) * ((n_len : ℝ) * (m1 : ℝ) * e0))
    (hm2_def : m2 = m1 + 2 * P.B * P.q * P.lSig * P.Gprod * 8 * P.q * m1)
    (hM1_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)⟩ J ≤ (n_len : ℝ) * (m1 : ℝ) * e0)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ) (hJ : IsValidProbeRawJoint P n_len J) :
    probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
      fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))⟩ J ≤
      (n_len : ℝ) * (m2 : ℝ) * e0 := by
  classical
  let P_plus : ℕ := ∑ r : Fin 4, ∑ j : Fin n_len, (ptTTarget P r - ptLLoad P p1 r j)
  let C1 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)
  let M1 : ForcedCenterModel T P n_len := ⟨Unit, ptUnitDist, ptHUnit, C1⟩
  let C2 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))
  have hswap_same := @permTest_swap_same T P hm hn hr n_len
  have hπ_diff : (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
      p1 iℓ.1 iℓ.2 ≠ (π_op iℓ.2 iℓ.1, sigRawSlot P iℓ.2))).card ≤
      P.lSig * P.Gprod * P_plus := hπ_diff
  have hP_plus_bnd : (P_plus : ℝ) ≤ 8 * (P.q : ℝ) * ((n_len : ℝ) * (m1 : ℝ) * e0) :=
    hP_plus_bnd
  have hM1_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len M1 J ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := hM1_probe
  have hsw := hswap_same ptUnitDist ptHUnit C1 C2 J hJ
  have herr : (∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ _s : Unit,
      (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * ptUnitDist Unit.unit *
        (if (fun ℓ => C1 R Unit.unit i ℓ) ≠ (fun ℓ => C2 R Unit.unit i ℓ)
          then (1 : ℝ) else 0)) ≤
      ((P.lSig * P.Gprod * P_plus : ℕ) : ℝ) := by
    have hpt_i : ∀ i : Fin n_len, (∑ R : Fin n_len → Fin 4 → Fin P.q,
        (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
          (if (fun ℓ => C1 R Unit.unit i ℓ) ≠ (fun ℓ => C2 R Unit.unit i ℓ)
            then (1 : ℝ) else 0)) ≤
        ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
          p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) := fun i => by
      have h1 : ∀ R, (if (fun ℓ => C1 R Unit.unit i ℓ) ≠ (fun ℓ => C2 R Unit.unit i ℓ)
          then (1 : ℝ) else 0) ≤
          ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
            p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) := fun R => by
        split_ifs with hne
        · have hex : ∃ ℓ0, C1 R Unit.unit i ℓ0 ≠ C2 R Unit.unit i ℓ0 := by
            by_contra hno; apply hne; funext ℓ; by_contra h1; exact hno ⟨ℓ, h1⟩
          obtain ⟨ℓ0, hℓ0⟩ := hex
          have hne_p : p1 i ℓ0 ≠ (π_op ℓ0 i, sigRawSlot P ℓ0) := fun hp => by
            apply hℓ0; dsimp [C1, C2]; rw [hp]
          have hpos : 1 ≤ (Finset.univ.filter (fun ℓ : Fin P.lSig =>
              p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card :=
            Finset.card_pos.mpr ⟨ℓ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_p⟩⟩
          exact_mod_cast hpos
        · exact Nat.cast_nonneg _
      calc
        _ ≤ ∑ _R : Fin n_len → Fin 4 → Fin P.q, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
                p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) :=
            Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (h1 R) (by positivity))
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc]
            have h1 : (((P.q ^ 4) ^ n_len : ℕ) : ℝ) * (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) =
                1 := by
              have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
              rw [← pow_mul, mul_comm 4 n_len, mul_one_div, div_self (by positivity)]
            rw [h1, one_mul]
    calc
      _ = ∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              (if (fun ℓ => C1 R Unit.unit i ℓ) ≠ (fun ℓ => C2 R Unit.unit i ℓ)
                then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
            simp [ptUnitDist]))
      _ ≤ ∑ i : Fin n_len, ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
            p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) :=
          Finset.sum_le_sum (fun i _ => hpt_i i)
      _ = ((∑ i : Fin n_len, (Finset.univ.filter (fun ℓ : Fin P.lSig =>
            p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℕ) : ℝ) := by push_cast; rfl
      _ = ((Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
            p1 iℓ.1 iℓ.2 ≠ (π_op iℓ.2 iℓ.1, sigRawSlot P iℓ.2))).card : ℝ) := by
          congr 1
          have hcard_i : ∀ i, (Finset.univ.filter (fun ℓ : Fin P.lSig =>
              p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card =
              ∑ ℓ : Fin P.lSig, if p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ) then 1 else 0 :=
            fun i => by simp [Finset.card_filter]
          simp_rw [hcard_i]; rw [Finset.card_filter]
          exact (Fintype.sum_prod_type (f := fun iℓ : Fin n_len × Fin P.lSig =>
            if p1 iℓ.1 iℓ.2 ≠ (π_op iℓ.2 iℓ.1, sigRawSlot P iℓ.2) then 1 else 0)).symm
      _ ≤ ((P.lSig * P.Gprod * P_plus : ℕ) : ℝ) := by exact_mod_cast hπ_diff
  have hm2_eq : (m2 : ℝ) = (m1 : ℝ) +
      2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) * 8 * (P.q : ℝ) * (m1 : ℝ) := by
    rw [hm2_def]; push_cast; ring
  have herr2 : 2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig * P.Gprod * P_plus : ℕ) : ℝ) ≤
      (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) *
        8 * (P.q : ℝ) * (m1 : ℝ)) * e0 := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hP_plus_bnd
      (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ))
    have heq_lhs : 2 * (P.B : ℝ) * (P.q : ℝ) *
        ((P.lSig : ℝ) * (P.Gprod : ℝ) * (P_plus : ℝ)) =
        2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) * (P_plus : ℝ) := by ring
    have heq_rhs : 2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) *
        (8 * (P.q : ℝ) * ((n_len : ℝ) * (m1 : ℝ) * e0)) =
        (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) *
          8 * (P.q : ℝ) * (m1 : ℝ)) * e0 := by ring
    linarith [hmul, heq_lhs, heq_rhs]
  have hm2_rhs : (n_len : ℝ) * (m2 : ℝ) * e0 = (n_len : ℝ) * (m1 : ℝ) * e0 +
      (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) *
        8 * (P.q : ℝ) * (m1 : ℝ)) * e0 := by
    rw [hm2_eq]; ring
  linarith [hM1_probe J hJ, hsw, mul_le_mul_of_nonneg_left herr (by positivity :
    0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ)), hm2_rhs, herr2]

private lemma permTest_aux_M3_probe (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (n_len : ℕ)
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len)) (mIdx : Fin P.lSig)
    (e0 : ℝ) (m2 m3 : ℕ) (hm3_def : m3 = m2 + 2 * P.B * P.q * 2 * m2 * P.epsInv)
    (hBm_card : ((Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)).card : ℝ) ≤
      2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0)
    (hM2_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m2 : ℝ) * e0)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ) (hJ : IsValidProbeRawJoint P n_len J) :
    let π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len) := fun ℓ =>
      if ℓ = mIdx then 1 else π_op ℓ
    probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
      fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))⟩ J ≤
      (n_len : ℝ) * (m3 : ℝ) * e0 := by
  classical
  intro π_op3
  let B_m_moved := Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)
  let C2 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))
  let M2 : ForcedCenterModel T P n_len := ⟨Unit, ptUnitDist, ptHUnit, C2⟩
  let C3 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  have hswap_same := @permTest_swap_same T P hm hn hr n_len
  have hBm_card : (B_m_moved.card : ℝ) ≤ 2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0 :=
    hBm_card
  have hM2_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len M2 J ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := hM2_probe
  have hsw := hswap_same ptUnitDist ptHUnit C2 C3 J hJ
  have herr : (∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ _s : Unit,
      (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * ptUnitDist Unit.unit *
        (if (fun ℓ => C2 R Unit.unit i ℓ) ≠ (fun ℓ => C3 R Unit.unit i ℓ)
          then (1 : ℝ) else 0)) ≤ (B_m_moved.card : ℝ) := by
    have hpt_i : ∀ i : Fin n_len, (∑ R : Fin n_len → Fin 4 → Fin P.q,
        (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
          (if (fun ℓ => C2 R Unit.unit i ℓ) ≠ (fun ℓ => C3 R Unit.unit i ℓ)
            then (1 : ℝ) else 0)) ≤ if i ∈ B_m_moved then (1 : ℝ) else 0 := fun i => by
      by_cases hi : i ∈ B_m_moved
      · simp only [hi, ↓reduceIte]
        calc _ ≤ ∑ _R : Fin n_len → Fin 4 → Fin P.q, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * 1 :=
              Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left
                (by split_ifs <;> norm_num) (by positivity))
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
              have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
              rw [← pow_mul, mul_comm 4 n_len, mul_one_div, div_self (by positivity)]
      · have hpi : π_op mIdx i = i := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have h0 : ∀ R, (fun ℓ => C2 R Unit.unit i ℓ) =
            (fun ℓ => C3 R Unit.unit i ℓ) := fun R => by
          funext ℓ; dsimp [C2, C3, π_op3]; by_cases hℓ : ℓ = mIdx
          · subst hℓ; simp [hpi]
          · simp [hℓ]
        simp [hi, h0]
    calc
      _ = ∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              (if (fun ℓ => C2 R Unit.unit i ℓ) ≠ (fun ℓ => C3 R Unit.unit i ℓ)
                then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by simp
              [ptUnitDist]))
      _ ≤ ∑ i : Fin n_len,
          if i ∈ B_m_moved then (1 : ℝ) else 0 := Finset.sum_le_sum (fun i _ => hpt_i i)
      _ = (B_m_moved.card : ℝ) := by simp
  have hm3_eq : (m3 : ℝ) = (m2 : ℝ) + 2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m2 : ℝ) *
      (P.epsInv : ℝ) := by
    rw [hm3_def]; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left (le_trans herr hBm_card)
    (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ))
  have hmul_eq : 2 * (P.B : ℝ) * (P.q : ℝ) *
      (2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0) =
      (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m2 : ℝ) * (P.epsInv : ℝ)) * e0 := by
    ring
  have hm3_rhs : (n_len : ℝ) * (m3 : ℝ) * e0 = (n_len : ℝ) * (m2 : ℝ) * e0 +
      (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m2 : ℝ) * (P.epsInv : ℝ)) * e0 := by
    rw [hm3_eq]; ring
  linarith [hM2_probe J hJ, hsw, hmul, hmul_eq, hm3_rhs]
-- Step 3B (`m4`): All-Latin on `M3` -> recover fixed `j_i` and `γ_i`

private lemma permTest_aux_Binv_no_err (T : PermTest) (P : CompilerParams)
    (hn : P.nOps = totalOps T) (hq : 0 < P.q) (hq32 : 32 ≤ P.q) (n_len : ℕ)
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P (fun _ _ => true) Rq ≠ 0)
    (i : Fin n_len) (hi : i ∈ ptBadMInv T P n_len σ1 mIdx)
    (η : ProbeNoiseSpace P) (hη : η.1 mIdx = none) :
    let π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len) := fun ℓ =>
      if ℓ = mIdx then 1 else π_op ℓ
    (1 : ℝ) ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
      (fun ℓ r => σ1 i ℓ (Rq r (π_op3 ℓ i) (sigRawSlot P ℓ))) η) : ℝ) := by
  classical
  intro π_op3
  have hnear_PL := permTest_near_PL P hq
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  have haff_inj := permTest_aff_inj P hq
  let zAll1 : Fin n_len → Fin 4 → Bool := fun _ _ => true
  let Bad_m_inv := ptBadMInv T P n_len σ1 mIdx
  have hi : i ∈ Bad_m_inv := hi
  let C3 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  unfold probePsiQ
  set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η
  have hnear : ∀ ℓ : Fin P.lSig,
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
      F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 1 := fun ℓ => by
    have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
        applyDisjointErr (fun r => C3 (Rq r) Unit.unit i ℓ) (η.1 ℓ) := by
      funext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
    have hdet := hdet_sig_eval (fun i ℓ => (π_op3 ℓ i,
        sigRawSlot P ℓ)) σ1 zAll1 Rq hJnz i ℓ
    rw [hsig_eq]
    have hpl := hnear_PL _ (η.1 ℓ) hdet.1
    rw [hdet.2.1] at hpl; simpa [zAll1] using hpl
  have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
    rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
  have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
    intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
  have hraw_lat : ∀ s : Fin 4, isLatinTuple P.q (fun r => Rq r i s) = true := fun s =>
    (maskSlotDist_props hq true).2.2 _ (by
      intro h0; apply hJnz; unfold permTestJMask
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ s) (by simpa [zAll1] using h0)))
  have h3_surj : Function.Surjective (fun r => Rq r i 3) := by
    intro y; have h := hraw_lat 3; unfold isLatinTuple at h
    rw [decide_eq_true_eq] at h; exact h y
  have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h3_surj, rfl⟩
  have hobs_exact : ∀ t : Fin P.q, probeObservedMarker P xs t.1 = (σ1 i mIdx t).1 := by
    intro t; obtain ⟨r, hr⟩ := h3_bij.2 t
    have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
      intro r'; have hraw := congrFun (hraw_eq 3) r'
      rw [hraw]; constructor <;> intro h
      · exact h3_bij.1 ((Fin.ext h).trans hr.symm)
      · subst h; exact congrArg Fin.val hr
    have hfind : (List.finRange P.q).find?
        (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
      rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
        (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1), ?_,
            fun r' hr' => ?_⟩
      · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
        conv_lhs => rw [← List.take_append_drop r.1 (List.finRange P.q)]
        rw [List.drop_eq_getElem_cons (by simp : r.1 < (List.finRange P.q).length), hget]
      · have hlt : r'.1 < r.1 := by
          rcases List.mem_take_iff_getElem.mp hr' with ⟨k, hkr_lt, hkr⟩
          simp only [List.getElem_finRange] at hkr
          have hval : k = r'.1 := congrArg Fin.val hkr
          have hk_lt : k < r.1 := lt_of_lt_of_le hkr_lt (Nat.min_le_left _ _)
          omega
        have hne' : r' ≠ r := fun h => by subst h; omega
        simp [huniq r', hne']
    have hmIdx_val : (⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩ : Fin P.lSig) = mIdx := by
      have hnot : ¬ mIdx.1 < P.lSig - 1 := by
        intro hlt
        have hs := hmIdx_slot
        unfold sigRawSlot at hs
        split_ifs at hs
        have hv := congrArg Fin.val hs
        dsimp only at hv
        have := Nat.mod_lt mIdx.1 (by omega : 0 < 3)
        omega
      exact Fin.ext (by dsimp only; have := mIdx.2; omega)
    unfold probeObservedMarker; rw [hfind]; dsimp only; rw [hmIdx_val]
    have hsig_r : mainSig P (xs r).1 mIdx =
        applyDisjointErr (fun r' => C3 (Rq r') Unit.unit i mIdx) (η.1 mIdx) r :=
      mainSig_mainIdxEncode P _ _ _ mIdx
    rw [hsig_r, hη]; dsimp [applyDisjointErr, C3, π_op3]
    simp [hmIdx_slot, hr]
  have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
    rw [hraw_eq 3]; by_contra hnt
    have hp : isPureTuple P.q hq (fun r => Rq r i 3) = true :=
      bool_eq_true_of_ne_false hnt
    have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
    linarith [(hV.1 hp).2.2, (hV.2.1 (hraw_lat 3)).2.2]
  have hzR : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1,
      by omega⟩)) =
      fun _ => 1 := by
    funext k; rw [hraw_eq]; exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hraw_lat _)).2.2
  have hzS : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
      F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
          by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
      fun _ => 1 := funext (fun ℓ => (hnear _).2)
  simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp3, hzR, hzS]
  generalize hfind_eq : findAffineDatum P.q P.mWords (probeObservedMarker P xs) = res
  cases res with
  | none => dsimp only; exact_mod_cast (show 1 ≤ P.K from P.K_pos)
  | some j =>
    have hfind : findAffineDatum P.q P.mWords (probeObservedMarker P xs) = some j := hfind_eq
    unfold findAffineDatum at hfind
    have hj := List.mem_of_find?_eq_some hfind
    have hγ := List.find?_some hfind
    have hj_lt : j < 9 ^ P.mWords := List.mem_range.mp hj
    rw [List.any_eq_true] at hγ; obtain ⟨γ, hγm, hlen⟩ := hγ
    have hγ_lt : γ < P.q := List.mem_range.mp hγm
    rw [decide_eq_true_eq] at hlen
    -- Since `σ1 i mIdx` and `affineMarker` are bijections agreeing on ≥ `q - 1` points,
    -- they agree everywhere!
    have hagree : ∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1 := by
      let M_set := Finset.univ.filter (fun t : Fin P.q =>
        (σ1 i mIdx t).1 = affineMarker P.q j γ t.1)
      have hM_ge : P.q - 1 ≤ M_set.card := by
        have hsub : ((List.range P.q).filter (fun t =>
            affineMarker P.q j γ t = probeObservedMarker P xs t)).toFinset ⊆
            M_set.image Fin.val := fun t ht => by
          have hm := List.mem_filter.mp (List.mem_toFinset.mp ht)
          have hlt := List.mem_range.mp hm.1
          have heq := of_decide_eq_true hm.2
          rw [hobs_exact ⟨t, hlt⟩] at heq
          exact Finset.mem_image.mpr ⟨⟨t, hlt⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, heq.symm⟩, rfl⟩
        have hnd : ((List.range P.q).filter (fun t =>
            affineMarker P.q j γ t = probeObservedMarker P xs t)).Nodup :=
          List.Nodup.filter _ List.nodup_range
        calc P.q - 1 ≤ _ := hlen
          _ = ((List.range P.q).filter _).toFinset.card :=
              (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (M_set.image Fin.val).card := Finset.card_le_card hsub
          _ ≤ M_set.card := Finset.card_image_le
      intro t
      by_cases ht : t ∈ M_set
      · exact (Finset.mem_filter.mp ht).2
      · exfalso
        have hfull : M_set = Finset.univ.erase t := by
          have hsub : M_set ⊆ Finset.univ.erase t := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => ht (h ▸ hx), Finset.mem_univ _⟩
          have hcard_eq : M_set.card = (Finset.univ.erase t).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this ⊢
            omega
          exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        let g_aff : Fin P.q → Fin P.q := fun x =>
          ⟨affineMarker P.q j γ x.1, Nat.mod_lt _ hq⟩
        have hbij_aff : Function.Bijective g_aff :=
          (Fintype.bijective_iff_injective_and_card _).mpr ⟨haff_inj j γ, rfl⟩
        obtain ⟨x0, hx0⟩ := hbij_aff.2 (σ1 i mIdx t)
        have hx_ne : x0 ≠ t := by
          intro h; subst h; exact ht (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, congrArg Fin.val hx0 |>.symm⟩)
        have hx0_m : x0 ∈ M_set := hfull ▸ Finset.mem_erase.mpr ⟨hx_ne,
            Finset.mem_univ _⟩
        have hax0 := (Finset.mem_filter.mp hx0_m).2
        have heq_f : σ1 i mIdx x0 = σ1 i mIdx t := by
          apply Fin.ext; rw [hax0, ← congrArg Fin.val hx0]
        exact hx_ne ((σ1 i mIdx).injective heq_f)
    have hacc_f : T.accept (colorMatchVec P.mWords j) = false := by
      dsimp only [Bad_m_inv, ptBadMInv] at hi
      by_contra hnt; apply (Finset.mem_filter.mp hi).2
      exact ⟨j, hj_lt, γ, hγ_lt, hagree, bool_eq_true_of_ne_false hnt⟩
    have h1 := psiPolyQ_const_one_of_accept_false P.mWords P.nOps (opRelList T)
      (wordNameIdx T) T.accept j
      (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
      (fun r _ => hn ▸ wordNameIdx_lt T r)
      hacc_f 1 (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
    exact_mod_cast h1.ge

private lemma permTest_aux_Binv_card (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len m3 : ℕ) (e0 : ℝ)
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3)
    (hM3_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ1 i ℓ (R ((if ℓ = mIdx then 1 else π_op ℓ) i)
          (sigRawSlot P ℓ))⟩ J ≤ (n_len : ℝ) * (m3 : ℝ) * e0) :
    ((ptBadMInv T P n_len σ1 mIdx).card : ℝ) ≤
      2 * (n_len : ℝ) * (m3 : ℝ) * (P.epsInv : ℝ) * e0 := by
  classical
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
  have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
    unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
  have hnear_PL := permTest_near_PL P hq
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  have hM2_signal0 := permTest_M2_signal0 T P hq n_len
  let zAll1 : Fin n_len → Fin 4 → Bool := fun _ _ => true
  have hzAll1_valid := permTestJMask_valid P zAll1
  let π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len) := fun ℓ =>
    if ℓ = mIdx then 1 else π_op ℓ
  let C3 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  let M3 : ForcedCenterModel T P n_len := ⟨Unit, ptUnitDist, ptHUnit, C3⟩
  have hM3_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len M3 J ≤ (n_len : ℝ) * (m3 : ℝ) * e0 := hM3_probe
  let Bad_m_inv := ptBadMInv T P n_len σ1 mIdx
  have hM3_lat := hM3_probe (permTestJMask P zAll1) hzAll1_valid
  have hpt_Rq : ∀ Rq (hJnz : permTestJMask P zAll1 Rq ≠ 0),
      (P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ) ≤
      ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) := by
    intro Rq hJnz
    have hraw_v := hzAll1_valid.2.2 Rq hJnz
    have hsig0 := hM2_signal0 (fun i ℓ => (π_op3 ℓ i, sigRawSlot P ℓ)) σ1 π_op3
      (fun _ _ => rfl) zAll1 Rq hJnz
    have hprob_sum : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
        (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
      have hpt_sum : ∀ i : Fin n_len,
          (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
          (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
              (V_empQ P.q (applyDisjointErr
                (fun r => C3 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
              (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
          (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) := fun i =>
        (probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
          (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) (hraw_v i)).2.1
      rw [Finset.sum_congr rfl (fun i _ => hpt_sum i), Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsig0, zero_add]
    rw [hprob_sum, mul_assoc (P.eps : ℝ)]; refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
    have hpsi_i : ∀ i : Fin n_len, (if i ∈ Bad_m_inv then (1 / 2 : ℝ) else 0) ≤
        ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
      intro i
      have hpn := probeNoiseProb_props P (fun r => Rq r i) (fun ℓ r => C3 (Rq r) Unit.unit i ℓ)
      have hnn : ∀ η : ProbeNoiseSpace P, 0 ≤
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) := fun η => by
        unfold probePsiQ
        set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η
        have hnear : ∀ ℓ : Fin P.lSig,
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
            F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 1 := fun ℓ => by
          have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
              applyDisjointErr (fun r => C3 (Rq r) Unit.unit i ℓ) (η.1 ℓ) := by
            funext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
          have hdet := hdet_sig_eval (fun i ℓ => (π_op3 ℓ i,
              sigRawSlot P ℓ)) σ1 zAll1 Rq hJnz i ℓ
          rw [hsig_eq]
          have hpl := hnear_PL _ (η.1 ℓ) hdet.1
          rw [hdet.2.1] at hpl; simpa [zAll1] using hpl
        have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
          rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
        have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
          intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
        have hraw_lat : ∀ s : Fin 4, isLatinTuple P.q (fun r => Rq r i s) = true := fun s =>
          (maskSlotDist_props hq true).2.2 _ (by
            intro h0; apply hJnz; unfold permTestJMask
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (Finset.prod_eq_zero (Finset.mem_univ s) (by simpa [zAll1] using h0)))
        have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
          rw [hraw_eq 3]; by_contra hnt
          have hp : isPureTuple P.q hq (fun r => Rq r i 3) = true :=
            bool_eq_true_of_ne_false hnt
          have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
          linarith [(hV.1 hp).2.2, (hV.2.1 (hraw_lat 3)).2.2]
        have hzR : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)) =
            fun _ => 1 := by
          funext k; rw [hraw_eq]; exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hraw_lat _)).2.2
        have hzS : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
            F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
            fun _ => 1 := funext (fun ℓ => (hnear _).2)
        simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp3, hzR, hzS]
        cases findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
        | none => positivity
        | some j =>
          exact_mod_cast psiPolyQ_const_nonneg P.mWords P.nOps (opRelList T)
            (wordNameIdx T) T.accept j
            (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
            (fun r _ => hn ▸ wordNameIdx_lt T r)
            1 (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
      by_cases hi : i ∈ Bad_m_inv
      · simp only [hi, ↓reduceIte]
        have hno_err : ∀ η : ProbeNoiseSpace P, η.1 mIdx = none →
            (1 : ℝ) ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) :=
          fun η hη => permTest_aux_Binv_no_err T P hn hq hq32 n_len π_op σ1 mIdx
            hmIdx_slot Rq hJnz i hi η hη
        have hprob_none : 1 / 2 ≤ ∑ η : ProbeNoiseSpace P,
            if η.1 mIdx = none then probeNoiseProb P η else 0 := by
          rw [hpn.2.1 mIdx none]; dsimp [disjointErrSigDist]
          have hqd := (permTestDeltaL_props P mIdx).2.1; linarith
        calc
          (1 / 2 : ℝ) ≤ ∑ η : ProbeNoiseSpace P,
                if η.1 mIdx = none then probeNoiseProb P η else 0 := hprob_none
          _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                  (fun ℓ r => C3 (Rq r) Unit.unit i ℓ) η) : ℝ) :=
              Finset.sum_le_sum (fun η _ => by
                by_cases hη : η.1 mIdx = none
                · simp only [hη, ↓reduceIte]
                  exact le_mul_of_one_le_right (hpn.1.1 η) (hno_err η hη)
                · simp only [hη, ↓reduceIte]
                  exact mul_nonneg (hpn.1.1 η) (hnn η))
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_nonneg (fun η _ => mul_nonneg (hpn.1.1 η) (hnn η))
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n_len)))
      (fun i _ => hpsi_i i)
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_comm _ (1 / 2 : ℝ)] at hsum_i
    exact hsum_i
  calc (Bad_m_inv.card : ℝ)
      = (P.epsInv : ℝ) * 2 * ((P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ)) := by
        have : (P.epsInv : ℝ) * (P.eps : ℝ) = 1 := by rw [mul_comm]; exact heps_inv
        calc (Bad_m_inv.card : ℝ) = ((P.epsInv : ℝ) * (P.eps : ℝ)) * (2 * (1 / 2 : ℝ)) *
            (Bad_m_inv.card : ℝ) := by rw [this]; ring
          _ = _ := by ring
    _ ≤ (P.epsInv : ℝ) * 2 * ((n_len : ℝ) * (m3 : ℝ) * e0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ)
            = ∑ Rq, permTestJMask P zAll1 Rq * ∑ _sq : Fin P.q → Unit, (∏ _r : Fin P.q, (1 : ℝ)) *
                ((P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ)) := by
              have hinner : (∑ _sq : Fin P.q → Unit, (∏ _r : Fin P.q, (1 : ℝ)) *
                  ((P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ))) =
                  (P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ) := by
                simp only [Finset.prod_const_one, one_mul, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fun, Fintype.card_unit, one_pow, nsmul_eq_mul, Nat.cast_one]
              simp_rw [hinner]
              rw [← Finset.sum_mul, hzAll1_valid.1.2, one_mul]
          _ ≤ _ := le_trans (Finset.sum_le_sum (fun Rq _ => by
              by_cases hJnz : permTestJMask P zAll1 Rq = 0
              · simp [hJnz]
              · exact mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin P.q → Unit))) (fun _ _ =>
                    mul_le_mul_of_nonneg_left (hpt_Rq Rq hJnz) (by simp)))
                  (hzAll1_valid.1.1 Rq))) hM3_lat
    _ = 2 * (n_len : ℝ) * (m3 : ℝ) * (P.epsInv : ℝ) * e0 := by ring
-- Build `j_i, γ_i` on every `i : Fin n_len` (replacing `i ∈ Bad_m_inv` with `(0, 0)`)

private lemma permTest_aux_M4_probe (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q)
    (n_len : ℕ) (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q)) (mIdx : Fin P.lSig)
    (e0 : ℝ) (m3 m4 : ℕ) (hm4_def : m4 = m3 + 2 * P.B * P.q * 2 * m3 * P.epsInv)
    (hBinv_card : ((ptBadMInv T P n_len σ1 mIdx).card : ℝ) ≤
      2 * (n_len : ℝ) * (m3 : ℝ) * (P.epsInv : ℝ) * e0)
    (hM3_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m3 : ℝ) * e0)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ) (hJ : IsValidProbeRawJoint P n_len J) :
    probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
      fun R _ i ℓ => ptSigma4 T P hq n_len σ1 mIdx i ℓ
        (R (π_op3 ℓ i) (sigRawSlot P ℓ))⟩ J ≤ (n_len : ℝ) * (m4 : ℝ) * e0 := by
  classical
  let Bad_m_inv := ptBadMInv T P n_len σ1 mIdx
  let j_i := ptJi T P n_len σ1 mIdx
  let γ_i := ptGammaI T P n_len σ1 mIdx
  let σ4 := ptSigma4 T P hq n_len σ1 mIdx
  have hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1 := by
    intro i t; dsimp [σ4, ptSigma4]; rw [p4c_ite_true_eq _ _ rfl]; rfl
  let C3 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  let M3 : ForcedCenterModel T P n_len := ⟨Unit, ptUnitDist, ptHUnit, C3⟩
  let C4 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  have hswap_same := @permTest_swap_same T P hm hn hr n_len
  have hBinv_card : (Bad_m_inv.card : ℝ) ≤
      2 * (n_len : ℝ) * (m3 : ℝ) * (P.epsInv : ℝ) * e0 := hBinv_card
  have hM3_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len M3 J ≤ (n_len : ℝ) * (m3 : ℝ) * e0 := hM3_probe
  have hsw := hswap_same ptUnitDist ptHUnit C3 C4 J hJ
  have herr : (∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ _s : Unit,
      (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * ptUnitDist Unit.unit *
        (if (fun ℓ => C3 R Unit.unit i ℓ) ≠ (fun ℓ => C4 R Unit.unit i ℓ)
          then (1 : ℝ) else 0)) ≤ (Bad_m_inv.card : ℝ) := by
    have hpt_i : ∀ i : Fin n_len, (∑ R : Fin n_len → Fin 4 → Fin P.q,
        (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
          (if (fun ℓ => C3 R Unit.unit i ℓ) ≠ (fun ℓ => C4 R Unit.unit i ℓ)
            then (1 : ℝ) else 0)) ≤ if i ∈ Bad_m_inv then (1 : ℝ) else 0 := fun i => by
      by_cases hi : i ∈ Bad_m_inv
      · simp only [hi, ↓reduceIte]
        calc _ ≤ ∑ _R : Fin n_len → Fin 4 → Fin P.q, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * 1 :=
              Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left
                (by split_ifs <;> norm_num) (by positivity))
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
              rw [← pow_mul, mul_comm 4 n_len, mul_one_div, div_self (by positivity)]
      · have hi' := hi; dsimp only [Bad_m_inv, ptBadMInv] at hi'
        have hex : ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
            (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
            T.accept (colorMatchVec P.mWords j) = true := by
          by_contra hno; exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        have h0 : ∀ R, (fun ℓ => C3 R Unit.unit i ℓ) =
            (fun ℓ => C4 R Unit.unit i ℓ) := fun R => by
          funext ℓ; dsimp [C3, C4]; by_cases hℓ : ℓ = mIdx
          · rw [hℓ]; apply Fin.ext
            rw [hσ4_mIdx i (R (π_op3 mIdx i) (sigRawSlot P mIdx))]
            dsimp [j_i, ptJi, γ_i, ptGammaI]; simp only [hex, ↓reduceDIte]
            exact (Classical.choose_spec (Classical.choose_spec hex).2).2.1 _
          · dsimp [σ4, ptSigma4]; simp [hℓ]
        rw [p4c_ite_false_eq _ _ hi]; simp [h0]
    calc
      _ = ∑ i : Fin n_len, ∑ R : Fin n_len → Fin 4 → Fin P.q,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              (if (fun ℓ => C3 R Unit.unit i ℓ) ≠ (fun ℓ => C4 R Unit.unit i ℓ)
                then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by simp
              [ptUnitDist]))
      _ ≤ ∑ i : Fin n_len,
          if i ∈ Bad_m_inv then (1 : ℝ) else 0 := Finset.sum_le_sum (fun i _ => hpt_i i)
      _ = (Bad_m_inv.card : ℝ) := by simp
  have hm4_eq : (m4 : ℝ) = (m3 : ℝ) + 2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m3 : ℝ) *
      (P.epsInv : ℝ) := by
    rw [hm4_def]; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left (le_trans herr hBinv_card)
    (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ))
  have hmul_eq : 2 * (P.B : ℝ) * (P.q : ℝ) *
      (2 * (n_len : ℝ) * (m3 : ℝ) * (P.epsInv : ℝ) * e0) =
      (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m3 : ℝ) * (P.epsInv : ℝ)) * e0 := by
    ring
  have hm4_rhs : (n_len : ℝ) * (m4 : ℝ) * e0 = (n_len : ℝ) * (m3 : ℝ) * e0 +
      (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m3 : ℝ) * (P.epsInv : ℝ)) * e0 := by
    rw [hm4_eq]; ring
  linarith [hM3_probe J hJ, hsw, hmul, hmul_eq, hm4_rhs]

private lemma permTest_aux_LF_ge_L (T : PermTest) {D r0 : ℚ} (rt : ℚ)
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    let P := compilerParamsOf T D r0 rt
    let mCoeff : ℕ := 1 + P.Sa * (P.lSig + 3) + 2 * P.B * P.q * (P.lSig + 7)
    let m1 : ℕ := mCoeff + 2 * P.B * P.q * (100000 * P.q ^ 2) * 4 * P.q * mCoeff
    let m2 : ℕ := m1 + 2 * P.B * P.q * P.lSig * P.Gprod * 8 * P.q * m1
    let m3 : ℕ := m2 + 2 * P.B * P.q * 2 * m2 * P.epsInv
    let m4 : ℕ := m3 + 2 * P.B * P.q * 2 * m3 * P.epsInv
    max (1 : ℚ) ((2 + ((∑ r : Fin T.words.length,
        (14 + 16 * T.words[r].length) : ℕ) : ℚ)) * ((m4 : ℚ) * (P.epsInv : ℚ))) *
      ((permTestE2 P : ℚ) * (8 * (permTestD1 P : ℚ) / r0)) ≤
      permTestLF T D r0 := by
  intro P mCoeff m1 m2 m3 m4
  let P0 := compilerParamsOf T D r0 (effR0 r0)
  have hP0_exact := @compilerParamsOf_exact T D r0 (effR0 r0) hD0 hD1 hr0
    (show r0 / 2 ≤ effR0 r0 by unfold effR0; simp only [hr0, ↓reduceIte]; linarith)
    (show effR0 r0 ≤ r0 by unfold effR0; simp [hr0])
  have hSa : P.Sa = P0.Sa := rfl
  have hlSig : P.lSig = P0.lSig := rfl
  have hB : P.B = P0.B := rfl
  have hq : P.q = P0.q := rfl
  have hGprod : P.Gprod = P0.Gprod := rfl
  have hepsInv : P.epsInv = P0.epsInv := rfl
  have hD1_eq : permTestD1 P = permTestD1 P0 := rfl
  have hE2_eq : permTestE2 P = permTestE2 P0 := rfl
  dsimp only [m4, m3, m2, m1, mCoeff]
  rw [hSa, hlSig, hB, hq, hGprod, hepsInv, hD1_eq, hE2_eq]
  unfold permTestLF permTestD1 permTestE2 permTestE0
  rw [hP0_exact.2.1, ← mul_assoc]
  exact le_max_iff.mpr (Or.inr (le_max_right _ _))

private lemma permTest_soundness_aux (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    {s : ℝ} (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    {u : ℝ} (hu0 : 0 < u) (hsu : s ≤ u ^ 2) :
    1 - testValue T ≤ (permTestLF T D r0 : ℝ) * u := by
  classical
  have hLF_ge1 : (1 : ℝ) ≤ (permTestLF T D r0 : ℝ) := by exact_mod_cast permTestLF_ge_one T D r0
  by_cases hbig : 1 ≤ (permTestLF T D r0 : ℝ) * u
  · have htv_nn : 0 ≤ testValue T := by
      let M1 : FinitePermModel T := ⟨1, zero_lt_one, fun _ => Equiv.refl _⟩
      have hmem : (acceptanceFrac T M1 : ℝ) ∈ { x : ℝ | ∃ M : FinitePermModel T,
          x = (acceptanceFrac T M : ℝ) } := ⟨M1, rfl⟩
      have hbdd : BddAbove { x : ℝ | ∃ M : FinitePermModel T, x = (acceptanceFrac T M : ℝ) } := by
        refine ⟨1, ?_⟩
        rintro _ ⟨M, rfl⟩
        unfold acceptanceFrac
        have hpos : (0 : ℚ) < (M.size : ℚ) := Nat.cast_pos.mpr M.hSize
        have hle : ((Finset.univ.filter (fun v => vertexPasses T M v = true)).card : ℚ) ≤
            (M.size : ℚ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M.size)
        exact_mod_cast (div_le_one hpos).mpr hle
      have hle : (acceptanceFrac T M1 : ℝ) ≤ testValue T := le_csSup hbdd hmem
      have hnn : 0 ≤ (acceptanceFrac T M1 : ℝ) := by
        unfold acceptanceFrac; positivity
      linarith
    linarith
  · have hu_lt : (permTestLF T D r0 : ℝ) * u < 1 := lt_of_not_ge hbig
    let P := compilerParamsOf T D r0 rt
    let P0 := compilerParamsOf T D r0 (effR0 r0)
    have hP0_exact := @compilerParamsOf_exact T D r0 (effR0 r0) hD0 hD1 hr0
      (show r0 / 2 ≤ effR0 r0 by unfold effR0; simp only [hr0, ↓reduceIte]; linarith)
      (show effR0 r0 ≤ r0 by unfold effR0; simp [hr0])
    have hLF_def : (permTestLF T D r0 : ℝ) ≥ max 1 (max ((4 * (5 + 4 * (permTestD1 P : ℝ))) /
        (r0 : ℝ))
        ((16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) / (r0 : ℝ))) := by
      have hLF_q : max (1 : ℚ) (max ((4 * (5 + 4 * (permTestD1 P : ℚ))) / r0)
          ((16 * (permTestD1 P : ℚ) * (permTestE0 P : ℚ)) / r0)) ≤ permTestLF T D r0 := by
        have hsame_D1 : permTestD1 P = permTestD1 P0 := rfl
        have hsame_E0 : permTestE0 P = permTestE0 P0 := rfl
        rw [hsame_D1, hsame_E0]
        unfold permTestLF permTestD1 permTestE0
        dsimp only
        rw [hP0_exact.2.1]
        exact le_max_iff.mpr (Or.inr (le_max_left _ _))
      exact_mod_cast hLF_q
    have hD1_bnd := compilerParams_D1_bounds P
    have hD1_pos : (0 : ℝ) < (permTestD1 P : ℝ) := by exact_mod_cast hD1_bnd.1
    have hr0R : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
    have hE0_pos : 0 < (permTestE0 P : ℝ) := by
      exact_mod_cast (show 0 < permTestE0 P from by unfold permTestE0; omega)
    have hu1 : u ≤ 1 := by nlinarith
    have hu_u0_1 : u ≤ (r0 : ℝ) / (4 * (5 + 4 * (permTestD1 P : ℝ))) := by
      have h1 : (4 * (5 + 4 * (permTestD1 P : ℝ))) / (r0 : ℝ) * u ≤ 1 := by
        have h3 : (4 * (5 + 4 * (permTestD1 P : ℝ))) / (r0 : ℝ) ≤ (permTestLF T D r0 : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right (1 : ℝ) _)) hLF_def
        nlinarith [mul_le_mul_of_nonneg_right h3 hu0.le]
      rw [le_div_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_right h1 hr0R.le
      have hrew : (4 * (5 + 4 * (permTestD1 P : ℝ)) / (r0 : ℝ) * u) * (r0 : ℝ) =
          u * (4 * (5 + 4 * (permTestD1 P : ℝ))) := by field [hr0R.ne']
      linarith
    have hu_u0_2 : u ≤ (r0 : ℝ) / (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) := by
      have h1 : (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) / (r0 : ℝ) * u ≤ 1 := by
        have h3 : (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) / (r0 : ℝ) ≤
            (permTestLF T D r0 : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right (1 : ℝ) _)) hLF_def
        nlinarith [mul_le_mul_of_nonneg_right h3 hu0.le]
      rw [le_div_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_right h1 hr0R.le
      have hrew : (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ) / (r0 : ℝ) * u) * (r0 : ℝ) =
          u * (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) := by field [hr0R.ne']
      linarith
    obtain ⟨n_len, hn_pos, _hc_le, M, hM_probe⟩ := permTest_extract_forced_model T hD0 hD1 hr0 hrt1
      hrt2 b hμ hl hcost hs_eq hu0 hu1 hsu ⟨hu_u0_1, hu_u0_2⟩
    let c : ℝ := (r0 : ℝ) / (8 * (permTestD1 P : ℝ))
    let e0 : ℝ := ((permTestE2 P : ℝ) / c) * u
    have hM_probe' : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len M J ≤ (n_len : ℝ) * e0 :=
      fun J hJ => (hM_probe J hJ).trans_eq (by dsimp [e0, c]; ring)
    have hc_pos : 0 < c := div_pos hr0R (by positivity)
    have he0_nn : 0 ≤ e0 := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hc_pos.le) hu0.le
    have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    have hq32 := P.q_ge_32
    have hm : P.mWords = T.words.length := rfl
    have hn : P.nOps = totalOps T := rfl
    have hr : P.numRels = (opRelList T).length := rfl
    -- Step 1 (`m1`): All-Latin test + `coloring_lemma_5_1`
    have hM_nonLat_sum := permTest_aux_nonLat_sum T P hm hn hr hq hq32 n_len M e0 hM_probe'
    have hcol_ex : ∀ (i : Fin n_len) (ℓ : Fin P.lSig),
        ∃ (k : Fin (n_len * 4)) (σ : Equiv.Perm (Fin P.q)),
          ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
            (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
              (if M.C ((rawSlotFlatEquiv P.q n_len).symm x) s i ℓ ≠ σ (x k)
                then (1 : ℝ) else 0) ≤
          (100000 * (P.q : ℝ) ^ 2) *
            (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
              permTestJMask P (fun _ _ => true) Rq *
              ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                  then (1 : ℝ) else 0)) :=
      fun i ℓ => permTest_aux_col_ex P hq hq32 n_len hn_pos M i ℓ
    choose k1 σ1 hkσ1 using hcol_ex
    let p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4 := fun i ℓ =>
      (⟨(k1 i ℓ).1 / 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (k1 i ℓ).2 (Nat.mul_comm _ _))⟩,
       ⟨(k1 i ℓ).1 % 4, Nat.mod_lt _ (by omega)⟩)
    let C1 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
      fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)
    let mCoeff : ℕ := 1 + P.Sa * (P.lSig + 3) + 2 * P.B * P.q * (P.lSig + 7)
    let m1 : ℕ := mCoeff + 2 * P.B * P.q * (100000 * P.q ^ 2) * 4 * P.q * mCoeff
    let m2 : ℕ := m1 + 2 * P.B * P.q * P.lSig * P.Gprod * 8 * P.q * m1
    let m3 : ℕ := m2 + 2 * P.B * P.q * 2 * m2 * P.epsInv
    let m4 : ℕ := m3 + 2 * P.B * P.q * 2 * m3 * P.epsInv
    have hmCoeff_ge1 : (1 : ℝ) ≤ (mCoeff : ℝ) := by exact_mod_cast (by omega : 1 ≤ mCoeff)
    have hM1_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit, C1⟩ J ≤
          (n_len : ℝ) * (m1 : ℝ) * e0 :=
      fun J hJ => permTest_aux_M1_probe T P hm hn hr hq n_len M e0 he0_nn hM_probe'
        k1 σ1 hkσ1 hM_nonLat_sum mCoeff m1 hmCoeff_ge1 rfl J hJ
    have hP_plus_bnd := permTest_aux_Pplus_bnd T P hm hn hr hq hq32 n_len m1 e0 he0_nn
      p1 σ1 hM1_probe
    obtain ⟨π_op, hπ_diff⟩ := permTest_repair_slots P hn_pos p1
    let C2 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
      fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))
    have hM2_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit, C2⟩ J ≤
          (n_len : ℝ) * (m2 : ℝ) * e0 :=
      fun J hJ => permTest_aux_M2_probe T P hm hn hr n_len p1 σ1 π_op hπ_diff e0
        m1 m2 hP_plus_bnd rfl hM1_probe J hJ
    let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
    have hmIdx_slot : sigRawSlot P mIdx = 3 := by unfold sigRawSlot; simp [mIdx]
    have hBm_card := permTest_soundness_step3_Bm T P hm hn hr hq hq32 n_len m2 e0 he0_nn
      π_op σ1 mIdx hmIdx_slot hM2_probe
    let π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len) := fun ℓ =>
      if ℓ = mIdx then 1 else π_op ℓ
    let C3 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
      fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
    have hM3_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit, C3⟩ J ≤
          (n_len : ℝ) * (m3 : ℝ) * e0 :=
      fun J hJ => permTest_aux_M3_probe T P hm hn hr n_len σ1 π_op mIdx e0 m2 m3 rfl
        hBm_card hM2_probe J hJ
    have hBinv_card := permTest_aux_Binv_card T P hm hn hr hq hq32 n_len m3 e0 π_op σ1 mIdx
      hmIdx_slot hM3_probe
    let j_i := ptJi T P n_len σ1 mIdx
    let γ_i := ptGammaI T P n_len σ1 mIdx
    have hjγ_lt : ∀ i, j_i i < 9 ^ P.mWords ∧ γ_i i < P.q := fun i => by
      dsimp [j_i, ptJi, γ_i, ptGammaI]; split_ifs with h
      · exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec (Classical.choose_spec h).2).1⟩
      · exact ⟨pow_pos (by norm_num) _, hq⟩
    let σ4 := ptSigma4 T P hq n_len σ1 mIdx
    have hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1 := by
      intro i t; dsimp [σ4, ptSigma4]; rw [p4c_ite_true_eq _ _ rfl]; rfl
    have hM4_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
          fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))⟩ J ≤
          (n_len : ℝ) * (m4 : ℝ) * e0 :=
      fun J hJ => permTest_aux_M4_probe T P hm hn hr hq n_len π_op3 σ1 mIdx e0 m3 m4 rfl
        hBinv_card hM3_probe J hJ
    have hπ3_mIdx : π_op3 mIdx = 1 := by simp [π_op3]
    obtain ⟨M_fin, hMfin_le⟩ := permTest_soundness_step4 T P hm hn hr hq hq32 n_len hn_pos m4
      e0 he0_nn π_op3 σ4 mIdx hmIdx_slot hπ3_mIdx j_i γ_i hjγ_lt hσ4_mIdx hM4_probe
    have hacc_Mfin : 1 - (acceptanceFrac T M_fin : ℝ) ≤ (permTestLF T D r0 : ℝ) * u := by
      have hLF_ge_L : ((2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
          ((m4 : ℝ) * (P.epsInv : ℝ)) * ((permTestE2 P : ℝ) / c)) ≤ (permTestLF T D r0 : ℝ) := by
        have hE2c : (permTestE2 P : ℝ) / c =
            (permTestE2 P : ℝ) * (8 * (permTestD1 P : ℝ) / (r0 : ℝ)) := by
          dsimp [c]; field [hr0R.ne', hD1_pos.ne']
        rw [hE2c]
        have hL_le := le_max_right (1 : ℝ) ((2 + ∑ r : Fin T.words.length,
          (14 + 16 * (T.words[r].length : ℝ))) * ((m4 : ℝ) * (P.epsInv : ℝ)))
        have hmul := mul_le_mul_of_nonneg_right hL_le (by positivity :
          0 ≤ (permTestE2 P : ℝ) * (8 * (permTestD1 P : ℝ) / (r0 : ℝ)))
        have hLF_eq : ((max 1 ((2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
            ((m4 : ℝ) * (P.epsInv : ℝ)))) * ((permTestE2 P : ℝ) * (8 * (permTestD1 P : ℝ) /
                (r0 : ℝ)))) ≤
            (permTestLF T D r0 : ℝ) := by
          have hLF_q : max (1 : ℚ) ((2 + ((∑ r : Fin T.words.length,
              (14 + 16 * T.words[r].length) : ℕ) : ℚ)) *
              ((m4 : ℚ) * (P.epsInv : ℚ))) *
              ((permTestE2 P : ℚ) * (8 * (permTestD1 P : ℚ) / r0)) ≤
              permTestLF T D r0 :=
            permTest_aux_LF_ge_L T rt hD0 hD1 hr0
          have hLF_r : ((max (1 : ℚ) ((2 + ((∑ r : Fin T.words.length,
              (14 + 16 * T.words[r].length) : ℕ) : ℚ)) *
              ((m4 : ℚ) * (P.epsInv : ℚ))) *
              ((permTestE2 P : ℚ) * (8 * (permTestD1 P : ℚ) / r0)) : ℚ) : ℝ) ≤
              (permTestLF T D r0 : ℝ) := by exact_mod_cast hLF_q
          push_cast at hLF_r
          exact hLF_r
        exact le_trans hmul hLF_eq
      calc 1 - (acceptanceFrac T M_fin : ℝ)
          ≤ (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
              ((m4 : ℝ) * (P.epsInv : ℝ) * e0) := hMfin_le
        _ = ((2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
              ((m4 : ℝ) * (P.epsInv : ℝ)) * ((permTestE2 P : ℝ) / c)) * u := by
            dsimp [e0]; ring
        _ ≤ (permTestLF T D r0 : ℝ) * u := mul_le_mul_of_nonneg_right hLF_ge_L hu0.le
    have htv_ge : (acceptanceFrac T M_fin : ℝ) ≤ testValue T := by
      have hbdd : BddAbove { x : ℝ | ∃ M : FinitePermModel T, x = (acceptanceFrac T M : ℝ) } := by
        refine ⟨1, ?_⟩; rintro _ ⟨M', rfl⟩; unfold acceptanceFrac
        have hpos : (0 : ℚ) < (M'.size : ℚ) := Nat.cast_pos.mpr M'.hSize
        have hle : ((Finset.univ.filter (fun v => vertexPasses T M' v = true)).card : ℚ) ≤
            (M'.size : ℚ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M'.size)
        exact_mod_cast (div_le_one hpos).mpr hle
      exact le_csSup hbdd ⟨M_fin, rfl⟩
    linarith

theorem permTest_soundness_core (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    (rt : ℝ) + ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤
      R_J (permTestToLossTable T D r0 rt) D hD0.le := by
  let L := permTestToLossTable T D r0 rt
  have hLF_pos : 0 < (permTestLF T D r0 : ℝ) := by exact_mod_cast permTestLF_pos T D r0
  have htv_le1 : testValue T ≤ 1 := by
    unfold testValue
    exact csSup_le ⟨(acceptanceFrac T ⟨1, zero_lt_one, fun _ => Equiv.refl _⟩ : ℝ), ⟨_, rfl⟩⟩ (by
      rintro _ ⟨M, rfl⟩; unfold acceptanceFrac
      have hpos : (0 : ℚ) < (M.size : ℚ) := Nat.cast_pos.mpr M.hSize
      have hle : ((Finset.univ.filter (fun v => vertexPasses T M v = true)).card : ℚ) ≤
          (M.size : ℚ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M.size)
      exact_mod_cast (div_le_one hpos).mpr hle)
  have hblock : ∀ b : ℕ+, (rt : ℝ) + ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤
      log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ) := by
    intro b
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    obtain ⟨μ, l, hμ, hl, hcost, hrate, hs_nn⟩ :=
      largest_JCover_eq62_channel T hD0 hD1 hr0 hrt1 hrt2 b
    let s : ℝ := ((b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ - (b.1 : ℝ) * (rt : ℝ)) / (b.1 : ℝ)
    have hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
        (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ := by
      dsimp [s]; field [hb_pos.ne']
    have hs_nonneg : 0 ≤ s := div_nonneg hs_nn hb_pos.le
    have hs_le_logK : (rt : ℝ) + s ≤ log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hb_pos
      have h1 : (b.1 : ℝ) * ((rt : ℝ) + s) = (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ := by
        rw [mul_add, hs_eq]
      have h2 : (b.1 : ℝ) * (log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ)) =
          log2 (K_J L b D hD0.le : ℝ) := mul_div_cancel₀ _ hb_pos.ne'
      have hrate' : (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ ≤
          log2 (K_J L b D hD0.le : ℝ) := hrate
      linarith [hrate']
    have hsq_le : ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤ s := by
      by_cases hs0 : s = 0
      · rw [hs0]
        have htv1 : 1 - testValue T = 0 := by
          have hnn : 0 ≤ 1 - testValue T := by linarith
          by_contra hne
          have hpos : 0 < 1 - testValue T := lt_of_le_of_ne hnn (Ne.symm hne)
          let u := (1 - testValue T) / (2 * (permTestLF T D r0 : ℝ))
          have hu0 : 0 < u := div_pos hpos (by positivity)
          have hle := permTest_soundness_aux T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq hu0
            (by rw [hs0]; positivity)
          have heq : (permTestLF T D r0 : ℝ) * u = (1 - testValue T) / 2 := by
            dsimp [u]; field [hLF_pos.ne']
          linarith
        rw [htv1, zero_div, zero_pow (by norm_num)]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
        let u := Real.sqrt s
        have hu0 : 0 < u := Real.sqrt_pos.mpr hs_pos
        have hsu : s ≤ u ^ 2 := by dsimp [u]; rw [Real.sq_sqrt hs_pos.le]
        have hle := permTest_soundness_aux T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq hu0 hsu
        have hdiv : (1 - testValue T) / (permTestLF T D r0 : ℝ) ≤ u :=
          (div_le_iff₀ hLF_pos).mpr (by rw [mul_comm]; exact hle)
        have hnn : 0 ≤ (1 - testValue T) /
            (permTestLF T D r0 : ℝ) := div_nonneg (by linarith) hLF_pos.le
        have hsq := pow_le_pow_left₀ hnn hdiv 2
        have hu_sq : u ^ 2 = s := Real.sq_sqrt hs_pos.le
        linarith
    linarith
  unfold R_J
  exact le_ciInf hblock

theorem permTest_equality_iff (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    testValue T = 1 ↔ R_J (permTestToLossTable T D r0 rt) D hD0.le = (rt : ℝ) := by
  have hsound := permTest_soundness_core T hD0 hD1 hr0 hrt1 hrt2
  constructor
  · intro h1
    have hcomp := permTest_completeness_core T h1 hD0 hD1 hr0 hrt1 hrt2
    rw [h1, sub_self, zero_div, zero_pow (by norm_num), add_zero] at hsound
    exact le_antisymm hcomp hsound
  · intro hEq
    rw [hEq] at hsound
    have hsq0 : ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤ 0 := by linarith
    have hzero : (1 - testValue T) / (permTestLF T D r0 : ℝ) = 0 := by
      have := le_antisymm hsq0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have hLF_ne : (permTestLF T D r0 : ℝ) ≠ 0 := by exact_mod_cast (permTestLF_pos T D r0).ne'
    have h1m : 1 - testValue T = 0 := (div_eq_zero_iff.mp hzero).resolve_right hLF_ne
    linarith

theorem permTest_gap_transfer (T : PermTest) {D r0 rt gap : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (hgap : 0 < gap) :
    (testValue T = 1 → R_J (permTestToLossTable T D r0 rt) D hD0.le = (rt : ℝ)) ∧
    (testValue T ≤ 1 - (gap : ℝ) →
      (rt : ℝ) + ((gap : ℝ) / (permTestLF T D r0 : ℝ)) ^ 2 ≤
        R_J (permTestToLossTable T D r0 rt) D hD0.le) := by
  refine ⟨(permTest_equality_iff T hD0 hD1 hr0 hrt1 hrt2).mp, fun hle => ?_⟩
  have hsound := permTest_soundness_core T hD0 hD1 hr0 hrt1 hrt2
  have hLF_pos : 0 < (permTestLF T D r0 : ℝ) := by exact_mod_cast permTestLF_pos T D r0
  have hgapR : (gap : ℝ) ≤ 1 - testValue T := by linarith
  have hdiv : (gap : ℝ) / (permTestLF T D r0 : ℝ) ≤
      (1 - testValue T) / (permTestLF T D r0 : ℝ) := div_le_div_of_nonneg_right hgapR hLF_pos.le
  have hsq := pow_le_pow_left₀ (div_nonneg (Rat.cast_nonneg.mpr hgap.le) hLF_pos.le) hdiv 2
  linarith

end RigidityAndSoundness

end UMT2
