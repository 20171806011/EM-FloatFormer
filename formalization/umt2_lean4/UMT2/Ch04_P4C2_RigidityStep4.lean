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
# UMT-2 Chapter 4 Part 4C2: Rigidity Step 4 Finite Model Extraction
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section RigidityStep4

/-! ### Module 6E-2: §5.4 Step 4 Finite Model Extraction -/

private def ptP0 (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (u : ℕ) (k : Fin 3) :
    Equiv.Perm (Fin n_len) :=
  if h : 1 ≤ u ∧ 3 * (u - 1) + k.1 < P.lSig - 1 then
    π_op3 ⟨3 * (u - 1) + k.1, by omega⟩
  else 1

private def ptZB (b : Bool) : ℝ := if b then 1 else 0

private def ptZBQ (b : Bool) : ℚ := if b then 1 else 0

private def ptDFail (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (j_i : Fin n_len → ℕ) : Finset (Fin n_len) :=
  Finset.univ.filter (fun i => T.accept (colorMatchVec P.mWords (j_i i)) = false)

private noncomputable def ptZFn (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ)
    (z0 : Fin n_len → Bool) : ℝ :=
  ∑ i : Fin n_len, ∑ r : Fin P.mWords,
    if colorMatchBit (j_i i) r.1 then
      (ptZB (z0 (ptP0 P π_op3 (wordNameIdx T r.1) 0 i)) - ptZB (z0 i)) ^ 2
    else 0

private noncomputable def ptCFn (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ)
    (z0 z1 z2 : Fin n_len → Bool) : ℝ :=
  let rd := fun (u : ℕ) (k : Fin 3) (i : Fin n_len) =>
    match k with
    | 0 => ptZB (z0 (ptP0 P π_op3 u 0 i))
    | 1 => ptZB (z1 (ptP0 P π_op3 u 1 i))
    | 2 => ptZB (z2 (ptP0 P π_op3 u 2 i))
  ∑ i : Fin n_len,
    ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (rd (opRelList T)[idx].1 0 i * rd (opRelList T)[idx].2.1 1 i -
          rd (opRelList T)[idx].2.2 0 i * rd 0 1 i)) +
     (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
        (rd u.1 0 i * rd u.1 2 i - rd 0 0 i * rd 0 2 i)) +
     (∑ rc : Fin P.mWords × Fin 3,
        let p := colorPairAt (j_i i) rc.1.1
        let bEq : ℝ := if p.2 = rc.2 then 1 else 0
        let cEq : ℝ := if p.1 = rc.2 then 1 else 0
        ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
          (bEq * rd (wordNameIdx T rc.1.1) 0 i *
              (rd (wordNameIdx T rc.1.1) 1 i - rd (wordNameIdx T rc.1.1) 2 i) -
            cEq * rd 0 0 i * (rd 0 1 i - rd 0 2 i))))

private def ptCRow (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ)
    (z1 : Fin n_len → Bool) (k : Fin n_len) (m : ℕ) : ℤ :=
  if h1 : m < (opRelList T).length then
    let rel := (opRelList T)[m]
    (if z1 (ptP0 P π_op3 rel.2.1 1 ((ptP0 P π_op3 rel.1 0).symm k)) then (1 : ℤ) else 0) -
      (if z1 ((ptP0 P π_op3 rel.2.2 0).symm k) then (1 : ℤ) else 0)
  else if h2 : m < (opRelList T).length + P.nOps then 0
  else if h3 : m < (opRelList T).length + P.nOps + 3 * P.mWords then
    let rem := m - ((opRelList T).length + P.nOps)
    let r : ℕ := rem / 3
    let d : Fin 3 := ⟨rem % 3, Nat.mod_lt _ (by omega)⟩
    let i_src := (ptP0 P π_op3 (wordNameIdx T r) 0).symm k
    let bEq : ℤ := if (colorPairAt (j_i i_src) r).2 = d then 1 else 0
    let cEq : ℤ := if (colorPairAt (j_i k) r).1 = d then 1 else 0
    bEq * (if z1 (ptP0 P π_op3 (wordNameIdx T r) 1 i_src) then 1 else 0) -
      cEq * (if z1 k then 1 else 0)
  else 0

private noncomputable def ptRSum (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ)
    (z1 : Fin n_len → Bool) (k : Fin n_len) : ℝ :=
  ∑ m ∈ Finset.range ((opRelList T).length + P.nOps + 3 * P.mWords),
    ((2 ^ m : ℕ) : ℝ) * (ptCRow T P π_op3 j_i z1 k m : ℝ)

private def ptFPSet (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ) :
    Finset (Fin n_len) :=
  Finset.univ.filter (fun k =>
    ∃ r : Fin P.mWords,
      colorMatchBit (j_i k) r.1 = true ∧ ptP0 P π_op3 (wordNameIdx T r.1) 0 k ≠ k)

private def ptMFPSet (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ) :
    Finset (Fin n_len) :=
  Finset.univ.filter (fun k =>
    ∃ r : Fin P.mWords,
      (ptP0 P π_op3 (wordNameIdx T r.1) 0).symm k = k ∧ colorMatchBit (j_i k) r.1 = false)

private lemma permTest_step4_find_j (P : CompilerParams)
    (hq : 0 < P.q) (hq32 : 32 ≤ P.q) (n_len : ℕ)
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ4 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3) (hπ3_mIdx : π_op3 mIdx = 1)
    (j_i γ_i : Fin n_len → ℕ) (hjγ_lt : ∀ i, j_i i < 9 ^ P.mWords ∧ γ_i i < P.q)
    (hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q) (i : Fin n_len) (η : ProbeNoiseSpace P)
    (h3_bij : Function.Bijective (fun r => Rq r i 3)) :
    findAffineDatum P.q P.mWords (probeObservedMarker P (probeNoiseTuple P (fun r => Rq r i)
      (fun ℓ r => σ4 i ℓ (Rq r (π_op3 ℓ i) (sigRawSlot P ℓ))) η)) = some (j_i i) := by
  classical
  have hmIdx_val : (⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩ : Fin P.lSig) = mIdx := by
    ext; by_contra hne
    have hlt : mIdx.1 < P.lSig - 1 := by
      have hne_val : mIdx.1 ≠ P.lSig - 1 := fun h => hne h.symm
      have := mIdx.2; omega
    have hs := hmIdx_slot
    unfold sigRawSlot at hs
    simp only [hlt, ↓reduceDIte, Fin.ext_iff] at hs
    omega
  have haff_unique := permTest_aff_unique P hq
  let C4 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η
  have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
    intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
  have hagree_ge : P.q - 1 ≤ (Finset.univ.filter (fun t : Fin P.q =>
      affineMarker P.q (j_i i) (γ_i i) t.1 = probeObservedMarker P xs t.1)).card := by
    let r_c : Fin P.q := match η.1 mIdx with | none => ⟨0, hq⟩ | some (r, _) => r
    let t_err : Fin P.q := Rq r_c i 3
    have hobs : ∀ t : Fin P.q, t ≠ t_err →
        probeObservedMarker P xs t.1 = affineMarker P.q (j_i i) (γ_i i) t.1 := by
      intro t ht; obtain ⟨r, hr⟩ := h3_bij.2 t; dsimp only at hr
      have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
      have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
        intro r'; have := congrFun (hraw_eq 3) r'
        rw [this]; constructor <;> intro h
        · exact h3_bij.1 ((Fin.ext h).trans hr.symm)
        · subst h; rw [hr]
      have hfind : (List.finRange P.q).find?
          (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
        rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
          (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1), ?_,
              fun r' hr' => ?_⟩
        · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
          have hsplit := List.take_append_drop r.1 (List.finRange P.q)
          rw [List.drop_eq_getElem_cons (by simp : r.1 < (List.finRange P.q).length),
            hget] at hsplit
          exact hsplit.symm
        · have hlt : r'.1 < r.1 := by
            rcases List.mem_take_iff_getElem.mp hr' with ⟨k', hk', hkr⟩
            rw [List.getElem_finRange] at hkr; rw [← hkr]
            exact lt_of_lt_of_le hk' (Nat.min_le_left _ _)
          have hne' : r' ≠ r := fun h => by subst h; omega
          rw [Bool.not_eq_true', decide_eq_false_iff_not, huniq r']; exact hne'
      unfold probeObservedMarker; rw [hfind]; dsimp only; rw [hmIdx_val]
      have hsig_r : mainSig P (xs r).1 mIdx =
          applyDisjointErr (fun r' => C4 (Rq r') Unit.unit i mIdx) (η.1 mIdx) r :=
        mainSig_mainIdxEncode P _ _ _ mIdx
      rw [hsig_r]
      have hc4 : (C4 (Rq r) Unit.unit i mIdx).1 =
          affineMarker P.q (j_i i) (γ_i i) t.1 := by
        dsimp [C4]
        rw [hπ3_mIdx, Equiv.Perm.coe_one, id_eq, hmIdx_slot, hr]
        exact hσ4_mIdx i t
      cases hηm : η.1 mIdx with
      | none => dsimp [applyDisjointErr]; exact hc4
      | some ra =>
        have hne_ra : r ≠ ra.1 := fun h => hrc (by rw [h]; dsimp [r_c]; rw [hηm])
        dsimp [applyDisjointErr]; simp only [hne_ra, ↓reduceIte]; exact hc4
    have hsub : Finset.univ.erase t_err ⊆ Finset.univ.filter (fun t : Fin P.q =>
        affineMarker P.q (j_i i) (γ_i i) t.1 =
            probeObservedMarker P xs t.1) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hobs t (Finset.mem_erase.mp ht).1).symm⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc; exact hc
  have hno_other : ∀ j' < 9 ^ P.mWords, j' ≠ j_i i → ∀ γ' < P.q,
      ((List.range P.q).filter (fun t =>
        affineMarker P.q j' γ' t = probeObservedMarker P xs t)).length < P.q - 1 := by
    intro j' hj' hne γ' _hγ'
    let r_c : Fin P.q := match η.1 mIdx with | none => ⟨0, hq⟩ | some (r, _) => r
    let t_err : Fin P.q := Rq r_c i 3
    have hobs : ∀ t : Fin P.q, t ≠ t_err →
        probeObservedMarker P xs t.1 = affineMarker P.q (j_i i) (γ_i i) t.1 := by
      intro t ht; obtain ⟨r, hr⟩ := h3_bij.2 t; dsimp only at hr
      have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
      have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
        intro r'; have := congrFun (hraw_eq 3) r'
        rw [this]; constructor <;> intro h
        · exact h3_bij.1 ((Fin.ext h).trans hr.symm)
        · subst h; rw [hr]
      have hfind : (List.finRange P.q).find?
          (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
        rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
          (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1), ?_,
              fun r' hr' => ?_⟩
        · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
          have hsplit := List.take_append_drop r.1 (List.finRange P.q)
          rw [List.drop_eq_getElem_cons (by simp : r.1 < (List.finRange P.q).length),
            hget] at hsplit
          exact hsplit.symm
        · have hlt : r'.1 < r.1 := by
            rcases List.mem_take_iff_getElem.mp hr' with ⟨k', hk', hkr⟩
            rw [List.getElem_finRange] at hkr; rw [← hkr]
            exact lt_of_lt_of_le hk' (Nat.min_le_left _ _)
          have hne' : r' ≠ r := fun h => by subst h; omega
          rw [Bool.not_eq_true', decide_eq_false_iff_not, huniq r']; exact hne'
      unfold probeObservedMarker; rw [hfind]; dsimp only; rw [hmIdx_val]
      have hsig_r : mainSig P (xs r).1 mIdx =
          applyDisjointErr (fun r' => C4 (Rq r') Unit.unit i mIdx) (η.1 mIdx) r :=
        mainSig_mainIdxEncode P _ _ _ mIdx
      rw [hsig_r]
      have hc4 : (C4 (Rq r) Unit.unit i mIdx).1 =
          affineMarker P.q (j_i i) (γ_i i) t.1 := by
        dsimp [C4]
        rw [hπ3_mIdx, Equiv.Perm.coe_one, id_eq, hmIdx_slot, hr]
        exact hσ4_mIdx i t
      cases hηm : η.1 mIdx with
      | none => dsimp [applyDisjointErr]; exact hc4
      | some ra =>
        have hne_ra : r ≠ ra.1 := fun h => hrc (by rw [h]; dsimp [r_c]; rw [hηm])
        dsimp [applyDisjointErr]; simp only [hne_ra, ↓reduceIte]; exact hc4
    let S' := Finset.univ.filter (fun t : Fin P.q =>
      affineMarker P.q j' γ' t.1 = probeObservedMarker P xs t.1)
    have hS'_le : S'.card ≤ P.q / 2 + 1 := by
      have hsub : S'.erase t_err ⊆ Finset.univ.filter (fun t : Fin P.q =>
          affineMarker P.q j' γ' t.1 =
              affineMarker P.q (j_i i) (γ_i i) t.1) := fun t ht => by
        have hm := Finset.mem_erase.mp ht
        have hf := (Finset.mem_filter.mp hm.2).2
        rw [hobs t hm.1] at hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      have hc1 := le_trans (Finset.card_le_card hsub)
        (haff_unique j' (j_i i) γ' (γ_i i) hj' (hjγ_lt i).1 hne)
      have hsub2 : S' ⊆ insert t_err (S'.erase t_err) := fun t ht => by
        by_cases hte : t = t_err
        · subst hte; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hte, ht⟩)
      exact le_trans (Finset.card_le_card hsub2) (le_trans (Finset.card_insert_le _ _)
          (by omega))
    have hlen_le : ((List.range P.q).filter (fun t =>
        affineMarker P.q j' γ' t = probeObservedMarker P xs t)).length ≤ S'.card := by
      have hnd' : ((List.range P.q).filter (fun t =>
          affineMarker P.q j' γ' t = probeObservedMarker P xs t)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd']
      have hsub2 : ((List.range P.q).filter (fun t =>
          affineMarker P.q j' γ' t = probeObservedMarker P xs t)).toFinset ⊆
          S'.image Fin.val := fun t ht => by
        have hm := List.mem_filter.mp (List.mem_toFinset.mp ht)
        have hlt := List.mem_range.mp hm.1
        exact Finset.mem_image.mpr ⟨⟨t, hlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, of_decide_eq_true hm.2⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub2) Finset.card_image_le
    omega
  unfold findAffineDatum
  have hmatch : (List.range P.q).any (fun γ => decide (P.q - 1 ≤
      ((List.range P.q).filter (fun t =>
        affineMarker P.q (j_i i) γ t = probeObservedMarker P xs t)).length)) = true := by
    rw [List.any_eq_true]; refine ⟨γ_i i, List.mem_range.mpr (hjγ_lt i).2, ?_⟩
    rw [decide_eq_true_eq]
    have hsub : (Finset.univ.filter (fun t : Fin P.q =>
        affineMarker P.q (j_i i) (γ_i i) t.1 =
            probeObservedMarker P xs t.1)).image Fin.val ⊆
        ((List.range P.q).filter (fun t =>
          affineMarker P.q (j_i i) (γ_i i) t = probeObservedMarker P xs t)).toFinset := by
      intro t ht; obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr t'.2,
        decide_eq_true (Finset.mem_filter.mp ht').2⟩)
    have hc := Finset.card_le_card hsub
    have hndm : ((List.range P.q).filter (fun t =>
        affineMarker P.q (j_i i) (γ_i i) t = probeObservedMarker P xs t)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      List.toFinset_card_of_nodup hndm] at hc
    exact le_trans hagree_ge hc
  rw [List.find?_eq_some_iff_append]
  refine ⟨hmatch, (List.range (9 ^ P.mWords)).take (j_i i),
    (List.range (9 ^ P.mWords)).drop (j_i i + 1), ?_, fun j' hj' => ?_⟩
  · have hget : (List.range (9 ^ P.mWords))[j_i i]'(by simp [(hjγ_lt i).1]) =
        j_i i := by simp
    have hsplit := List.take_append_drop (j_i i) (List.range (9 ^ P.mWords))
    rw [List.drop_eq_getElem_cons (by simp [(hjγ_lt i).1]), hget] at hsplit
    exact hsplit.symm
  · rw [Bool.not_eq_true']
    by_contra hne
    have hany : (List.range P.q).any (fun γ => decide (P.q - 1 ≤ ((List.range P.q).filter
        (fun t => affineMarker P.q j' γ t = probeObservedMarker P xs t)).length)) = true :=
      Bool.eq_true_of_ne_false hne
    rw [List.any_eq_true] at hany; rcases hany with ⟨γ', hγ', hlen⟩
    have hlt : j' < j_i i := by
      rcases List.mem_take_iff_getElem.mp hj' with ⟨k', hk', hkj⟩
      have hlt_k : k' < j_i i := lt_of_lt_of_le hk' (Nat.min_le_left _ _)
      simp only [List.getElem_range] at hkj; omega
    have hbad := hno_other j' (lt_trans hlt (hjγ_lt i).1) hlt.ne γ' (List.mem_range.mp hγ')
    have hge := of_decide_eq_true hlen; omega

private noncomputable def ptCTerm (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ)
    (z0 z1 z2 : Fin n_len → Bool) (i : Fin n_len) : ℝ :=
  let π_op0 := ptP0 P π_op3
  let zBool := ptZB
  (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
      (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
          zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
        zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 i))) +
   (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
      (zBool (z0 (π_op0 u.1 0 i)) * zBool (z2 (π_op0 u.1 2 i)) -
        zBool (z0 i) * zBool (z2 i))) +
   (∑ rc : Fin P.mWords × Fin 3,
      let p := colorPairAt (j_i i) rc.1.1
      let bEq : ℝ := if p.2 = rc.2 then 1 else 0
      let cEq : ℝ := if p.1 = rc.2 then 1 else 0
      ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
        (bEq * zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
            (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
              zBool (z2 (π_op0 (wordNameIdx T rc.1.1) 2 i))) -
          cEq * zBool (z0 i) * (zBool (z1 i) - zBool (z2 i))))

private lemma permTestJMask_slot_nz (P : CompilerParams) {n_len : ℕ}
    (z : Fin n_len → Fin 4 → Bool) (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P z Rq ≠ 0) (i : Fin n_len) (s : Fin 4) :
    maskSlotDist P.q (z i s) (fun r => Rq r i s) ≠ 0 := by
  intro h0; apply hJnz; unfold permTestJMask
  have hprod_i : (∏ s' : Fin 4, maskSlotDist P.q (z i s') (fun r => Rq r i s')) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s) h0
  exact Finset.prod_eq_zero (Finset.mem_univ i) hprod_i

private lemma permTest_step4_psi_eq (T : PermTest) (P : CompilerParams)
    (_hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (_hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ4 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3) (hπ3_mIdx : π_op3 mIdx = 1)
    (j_i γ_i : Fin n_len → ℕ) (hjγ_lt : ∀ i, j_i i < 9 ^ P.mWords ∧ γ_i i < P.q)
    (hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1)
    (z0 z1 z2 : Fin n_len → Bool) (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P (fun i s =>
      if s = 0 then z0 i else if s = 1 then z1 i else if s = 2 then z2 i else true) Rq ≠ 0)
    (i : Fin n_len) (η : ProbeNoiseSpace P) :
    (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
      (fun ℓ r => σ4 i ℓ (Rq r (π_op3 ℓ i) (sigRawSlot P ℓ))) η) : ℝ) =
    (if i ∈ ptDFail T P j_i then (1 : ℝ) else 0) +
    (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
      (ptZB (z0 (ptP0 P π_op3 (wordNameIdx T r.1) 0 i)) - ptZB (z0 i)) ^ 2 else 0) +
    ptCTerm T P π_op3 j_i z0 z1 z2 i := by
  classical
  have hnear_PL := permTest_near_PL P hq
  have hread1 := permTest_read1 P
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  let C4 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  let π_op0 := ptP0 P π_op3
  let zBool := ptZB
  let zBoolQ := ptZBQ
  let D_fail_set := ptDFail T P j_i
  let z : Fin n_len → Fin 4 → Bool := fun i s =>
    if s = 0 then z0 i else if s = 1 then z1 i else if s = 2 then z2 i else true
  let xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η
  have hnear : ∀ ℓ : Fin P.lSig,
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
      F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) =
        if z (π_op3 ℓ i) (sigRawSlot P ℓ) then 1 else 0 := fun ℓ => by
    have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
        applyDisjointErr (fun r => C4 (Rq r) Unit.unit i ℓ) (η.1 ℓ) := by
      funext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
    have hdet := hdet_sig_eval (fun i ℓ => (π_op3 ℓ i, sigRawSlot P ℓ)) σ4 z Rq hJnz i ℓ
    rw [hsig_eq]
    have hpl := hnear_PL _ (η.1 ℓ) hdet.1
    rw [hdet.2.1] at hpl; exact hpl
  have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
    rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
  have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
    intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
  have hz_raw_eq : ∀ k : Fin 3,
      F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩) =
      zBoolQ (z i ⟨k.1, by omega⟩) := fun k => by
    rw [hraw_eq]
    have hk := (maskSlotDist_props hq (z i ⟨k.1, by omega⟩)).2.2 _
      (permTestJMask_slot_nz P z Rq hJnz i ⟨k.1, by omega⟩)
    cases hz_k : z i ⟨k.1, by omega⟩
    · simp only [hz_k, Bool.false_eq_true, ↓reduceIte] at hk
      simp [zBoolQ, ptZBQ, ((V_empQ_pure_latin_and_err hq32 _).1 hk).2.2]
    · simp only [hz_k, ↓reduceIte] at hk
      simp [zBoolQ, ptZBQ, ((V_empQ_pure_latin_and_err hq32 _).2.1 hk).2.2]
  have hlat3 : isLatinTuple P.q (fun r => Rq r i 3) = true :=
    (maskSlotDist_props hq true).2.2 _
      (by simpa [z] using permTestJMask_slot_nz P z Rq hJnz i 3)
  have h3_surj : ∀ x : Fin P.q, ∃ r : Fin P.q, Rq r i 3 = x := of_decide_eq_true hlat3
  have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h3_surj, rfl⟩
  have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
    rw [hraw_eq 3]; by_contra hnt
    have hp : isPureTuple P.q hq (fun r => Rq r i 3) = true :=
      Bool.eq_true_of_ne_false hnt
    have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
    linarith [(hV.1 hp).2.2, (hV.2.1 hlat3).2.2]
  have hfind_j : findAffineDatum P.q P.mWords (probeObservedMarker P xs) = some (j_i i) :=
    permTest_step4_find_j P hq hq32 n_len π_op3 σ4 mIdx hmIdx_slot
      hπ3_mIdx j_i γ_i hjγ_lt hσ4_mIdx Rq i η h3_bij
  have hread_eq : ∀ u (hu : u < P.nOps) (k : Fin 3),
      (if u = 0 then F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)
       else if h : 3 * (u - 1) + k.1 < 3 * (P.nOps - 1) + 1 then
         F_empQ P.q (fun r => mainSig P (xs r).1 ⟨3 * (u - 1) + k.1, by
           unfold CompilerParams.lSig; exact h⟩) else 0) =
      zBoolQ (match k with
        | 0 => z0 (π_op0 u 0 i)
        | 1 => z1 (π_op0 u 1 i)
        | 2 => z2 (π_op0 u 2 i)) := fun u hu k => by
    have hk3 : k.1 < 3 := k.2
    let v_raw : Fin 3 → ℚ := fun k => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)
    let s_sig : Fin (3 * (P.nOps - 1) + 1) → ℚ := fun ℓ =>
      F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
    have hread1_u := hread1 v_raw s_sig u hu k
    dsimp only [v_raw, s_sig] at hread1_u
    rw [hread1_u]; split_ifs with h1u
    · have hlt_m : 3 * (u - 1) + k.1 < P.lSig - 1 := by
        have : u - 1 ≤ P.nOps - 2 := by omega
        have : k.1 ≤ 2 := by omega
        unfold CompilerParams.lSig; omega
      let ℓ : Fin P.lSig := ⟨3 * (u - 1) + k.1, by unfold CompilerParams.lSig; omega⟩
      have hℓ_eq := (hnear ℓ).2
      have hs_eq : sigRawSlot P ℓ = ⟨k.1, by omega⟩ := by
        unfold sigRawSlot; dsimp only [ℓ]; simp only [hlt_m, ↓reduceDIte]
        ext; dsimp only [ℓ]
        rw [Nat.add_comm (3 * (u - 1)) k.1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk3]
      rw [hℓ_eq, hs_eq]
      have hπ_eq : π_op0 u k i = π_op3 ℓ i := by
        dsimp [π_op0, ptP0, ℓ]; simp only [h1u, hlt_m, and_self, ↓reduceDIte]
      rw [← hπ_eq]; fin_cases k <;> simp [z, zBoolQ, ptZBQ]
    · rw [hz_raw_eq k]
      have hu0 : u = 0 := by omega
      subst hu0
      have hπ0 : ∀ c : Fin 3, π_op0 0 c i = i := fun c => by simp [π_op0, ptP0]
      rw [hπ0 0, hπ0 1, hπ0 2]; fin_cases k <;> simp [z, zBoolQ, ptZBQ]
  have hpsi_eq_Q : probePsiQ T P xs =
      (((if i ∈ D_fail_set then (1 : ℚ) else 0) +
        (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
          (zBoolQ (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBoolQ (z0 i)) ^ 2 else 0)) +
       (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
          (zBoolQ (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
              zBoolQ (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
            zBoolQ (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBoolQ (z1 i)))) +
      (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) *
          (zBoolQ (z0 (π_op0 u.1 0 i)) * zBoolQ (z2 (π_op0 u.1 2 i)) -
            zBoolQ (z0 i) * zBoolQ (z2 i))) +
      (∑ rc : Fin P.mWords × Fin 3,
          let p := colorPairAt (j_i i) rc.1.1
          let bEq : ℚ := if p.2 = rc.2 then 1 else 0
          let cEq : ℚ := if p.1 = rc.2 then 1 else 0
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℚ) *
            (bEq * zBoolQ (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                (zBoolQ (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
                  zBoolQ (z2 (π_op0 (wordNameIdx T rc.1.1) 2 i))) -
              cEq * zBoolQ (z0 i) * (zBoolQ (z1 i) - zBoolQ (z2 i)))) := by
    unfold probePsiQ; dsimp only
    have hite1 : ∀ (a b : ℚ), (if (!((List.finRange P.lSig).all (fun ℓ =>
        isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)))) = true then a else b) = b :=
      fun _ _ => by rw [hnearAll]; simp
    have hite2 : ∀ (a b : ℚ), (if isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = true
        then a else b) = b :=
      fun _ _ => by rw [hnp3]; simp
    rw [hite1, hite2, hfind_j]; dsimp only
    unfold psiPolyQ; dsimp only
    have h0_eq : ∀ k : Fin 3, F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩) =
        zBoolQ (match k with | 0 => z0 i | 1 => z1 i | 2 => z2 i) := fun k => by
      rw [hz_raw_eq k]; fin_cases k <;> simp [z]
    have hn_pos : 0 < P.nOps := by rw [hn]; exact totalOps_pos T
    have hread0 : ∀ k : Fin 3,
        (if (0 : ℕ) = 0 then F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)
         else if h : 3 * ((0 : ℕ) - 1) + k.1 < 3 * (P.nOps - 1) + 1 then
           F_empQ P.q (fun r => mainSig P (xs r).1 ⟨3 * ((0 : ℕ) - 1) + k.1, by
             unfold CompilerParams.lSig; exact h⟩) else 0) =
        zBoolQ (match k with | 0 => z0 i | 1 => z1 i | 2 => z2 i) := fun k => by
      rw [hread_eq 0 hn_pos k]
      have hπ0 : ∀ c : Fin 3, π_op0 0 c i = i := fun c => by simp [π_op0, ptP0]
      rw [hπ0 0, hπ0 1, hπ0 2]
    have hacc : (1 - if T.accept (colorMatchVec P.mWords (j_i i)) then (1 : ℚ) else 0) =
        if i ∈ D_fail_set then 1 else 0 := by
      by_cases ha : T.accept (colorMatchVec P.mWords (j_i i)) = true <;>
        simp [D_fail_set, ptDFail, ha]
    rw [hacc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hb : colorMatchBit (j_i i) r.1
      · have hite_b : ∀ (a b : ℚ), (if colorMatchBit (j_i i) r.1 = true then a else b) = a :=
          fun _ _ => by simp [hb]
        rw [hite_b, hite_b, hread_eq _ (hn ▸ wordNameIdx_lt T r.1) 0, h0_eq 0]
      · have hite_b : ∀ (a b : ℚ), (if colorMatchBit (j_i i) r.1 = true then a else b) = b :=
          fun _ _ => by simp [hb]
        rw [hite_b, hite_b]
    · refine Finset.sum_congr rfl (fun idx _ => ?_)
      have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
      rw [hread_eq _ (hn ▸ hlt.1) 0, hread_eq _ (hn ▸ hlt.2.1) 1,
        hread_eq _ (hn ▸ hlt.2.2) 0, hread0 1]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [hread_eq u.1 u.2 0, hread_eq u.1 u.2 2, hread0 0, hread0 2]
    · refine Finset.sum_congr rfl (fun rc _ => ?_)
      have hw := hn ▸ wordNameIdx_lt T rc.1.1
      rw [hread_eq _ hw 0, hread_eq _ hw 1, hread_eq _ hw 2, hread0 0, hread0 1, hread0 2]
  rw [show probeNoiseTuple P (fun r => Rq r i)
      (fun ℓ r => σ4 i ℓ (Rq r (π_op3 ℓ i) (sigRawSlot P ℓ))) η = xs from rfl, hpsi_eq_Q]
  have hz_cast : ∀ b : Bool, ((zBoolQ b : ℚ) : ℝ) = zBool b := fun b => by
    cases b <;> simp [zBoolQ, ptZBQ, zBool, ptZB]
  have hite_r : ∀ (p : Prop) [Decidable p] (a : ℚ),
      ((if p then a else (0 : ℚ) : ℚ) : ℝ) = if p then (a : ℝ) else 0 := fun _ _ => by
    split_ifs <;> norm_num
  dsimp only; push_cast; simp_rw [hite_r]; push_cast; simp_rw [hz_cast]
  dsimp only [ptCTerm]; push_cast; simp only [add_assoc]; rfl

private lemma permTest_step4_DZ_C_le (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len m4 : ℕ) (e0 : ℝ)
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ4 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3) (hπ3_mIdx : π_op3 mIdx = 1)
    (j_i γ_i : Fin n_len → ℕ) (hjγ_lt : ∀ i, j_i i < 9 ^ P.mWords ∧ γ_i i < P.q)
    (hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1)
    (hM4_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m4 : ℝ) * e0)
    (z0 z1 z2 : Fin n_len → Bool) :
    ((ptDFail T P j_i).card : ℝ) + ptZFn T P π_op3 j_i z0 +
      ptCFn T P π_op3 j_i z0 z1 z2 ≤ (n_len : ℝ) * ((m4 : ℝ) * (P.epsInv : ℝ) * e0) := by
  classical
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
  have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
    unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
  have hM2_signal0 := permTest_M2_signal0 T P hq n_len
  let C4 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  let π_op0 := ptP0 P π_op3
  let zBool := ptZB
  let D_fail_set := ptDFail T P j_i
  let D_fail : ℝ := (D_fail_set.card : ℝ)
  let Z_fn := ptZFn T P π_op3 j_i
  let C_fn := ptCFn T P π_op3 j_i
  let z : Fin n_len → Fin 4 → Bool := fun i s =>
    if s = 0 then z0 i else if s = 1 then z1 i else if s = 2 then z2 i else true
  have hz_valid := permTestJMask_valid P z
  have hM4_z := hM4_probe (permTestJMask P z) hz_valid
  have hpt_Rq : ∀ Rq (hJnz : permTestJMask P z Rq ≠ 0),
      (P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2) ≤
      ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) := by
    intro Rq hJnz
    have hraw_v := hz_valid.2.2 Rq hJnz
    have hsig0 := hM2_signal0 (fun i ℓ => (π_op3 ℓ i, sigRawSlot P ℓ)) σ4 π_op3
      (fun _ _ => rfl) z Rq hJnz
    have hprob_sum : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
        (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
      have hrow_eq : ∀ i : Fin n_len,
          (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
          (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
                (V_empQ P.q (applyDisjointErr (fun r => C4 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
              (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
          (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ) := fun i =>
        (probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) (hraw_v i)).2.1
      rw [Finset.sum_congr rfl (fun i _ => hrow_eq i), Finset.sum_add_distrib, hsig0, zero_add,
        ← Finset.mul_sum]
    rw [hprob_sum]; refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
    have hpsi_eq := fun i η => permTest_step4_psi_eq T P hm hn hr hq hq32 n_len π_op3 σ4 mIdx
      hmIdx_slot hπ3_mIdx j_i γ_i hjγ_lt hσ4_mIdx z0 z1 z2 Rq hJnz i η
    have hsum_i : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ)) =
        D_fail + Z_fn z0 + C_fn z0 z1 z2 := by
      have hpt_i : ∀ i : Fin n_len, (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ)) =
          (if i ∈ D_fail_set then (1 : ℝ) else 0) +
          (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
            (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBool (z0 i)) ^ 2 else 0) +
          ptCTerm T P π_op3 j_i z0 z1 z2 i := fun i => by
        have hpn := (probeNoiseProb_props P (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) Unit.unit i ℓ)).1
        dsimp only [C4]
        simp_rw [hpsi_eq i, ← Finset.sum_mul, hpn.2, one_mul]; rfl
      rw [Finset.sum_congr rfl (fun i _ => hpt_i i)]
      simp_rw [Finset.sum_add_distrib]
      have hD_eq : ∑ i : Fin n_len, (if i ∈ D_fail_set then (1 : ℝ) else 0) = D_fail := by
        simp [D_fail]
      rw [hD_eq]; dsimp [Z_fn, ptZFn, C_fn, ptCFn, ptCTerm]
      rw [show ptP0 P π_op3 = π_op0 from rfl, show ptZB = zBool from rfl]
      simp_rw [Finset.sum_add_distrib]
      simp only [show ∀ k : Fin 3, ∀ i, π_op0 0 k i = i from fun _ _ => by simp [π_op0, ptP0]]
    rw [hsum_i]
  have havg : (P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2) ≤ (n_len : ℝ) * (m4 : ℝ) *
      e0 := by
    calc
      _ = ∑ Rq, permTestJMask P z Rq * ∑ _sq : Fin P.q → Unit, (∏ _r : Fin P.q, (1 : ℝ)) *
            ((P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2)) := by
          have hsq1 : (∑ _sq : Fin P.q → Unit, (∏ _r : Fin P.q, (1 : ℝ)) *
              ((P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2))) =
              (P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2) := by
            have hcard : Fintype.card (Fin P.q → Unit) = 1 := by
              rw [Fintype.card_fun, Fintype.card_unit, one_pow]
            simp_rw [Finset.prod_const_one, one_mul]
            rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
          rw [Finset.sum_congr rfl (fun Rq _ => congrArg (permTestJMask P z Rq * ·) hsq1)]
          rw [← Finset.sum_mul, hz_valid.1.2, one_mul]
      _ ≤ ∑ Rq, permTestJMask P z Rq * ∑ _sq : Fin P.q → Unit, (∏ _r : Fin P.q, (1 : ℝ)) *
            ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ) -
                ((P.B : ℝ) + permTestDs P)) :=
          Finset.sum_le_sum (fun Rq _ => by
            by_cases hJnz : permTestJMask P z Rq = 0
            · simp [hJnz]
            · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
                mul_le_mul_of_nonneg_left (hpt_Rq Rq hJnz) (by simp))) (hz_valid.1.1 Rq))
      _ ≤ (n_len : ℝ) * (m4 : ℝ) * e0 := hM4_z
  have hm := mul_le_mul_of_nonneg_left havg hepsInv_pos.le
  have hrew : (P.epsInv : ℝ) * ((P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2)) =
      D_fail + Z_fn z0 + C_fn z0 z1 z2 := by
    rw [← mul_assoc, show (P.epsInv : ℝ) * (P.eps : ℝ) =
        1 from by rw [mul_comm]; exact heps_inv,
      one_mul]
  rw [hrew] at hm; exact le_trans hm (le_of_eq (by ring))

private lemma permTest_step4_C_neg (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ)
    (z0 z1 z2 : Fin n_len → Bool) :
    ptCFn T P π_op3 j_i z0 (fun i => !(z1 i)) (fun i => !(z2 i)) =
      - ptCFn T P π_op3 j_i z0 z1 z2 := by
  let π_op0 := ptP0 P π_op3
  let zBool := ptZB
  let C_fn := ptCFn T P π_op3 j_i
  have hnot : ∀ b : Bool, zBool (!b) = 1 - zBool b := fun b => by cases b <;> simp [zBool, ptZB]
  have hadd0 : C_fn z0 (fun i => !(z1 i)) (fun i => !(z2 i)) + C_fn z0 z1 z2 = 0 := by
    dsimp [C_fn, ptCFn]
    rw [show ptP0 P π_op3 = π_op0 from rfl, show ptZB = zBool from rfl]
    have hrearr : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
        (a1 + a2 + a3) + (b1 + b2 + b3) = (a1 + b1) + (a2 + b2) + (a3 + b3) :=
      fun _ _ _ _ _ _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    rw [hrearr]
    have hrel :
        (∑ i : Fin n_len, ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
          (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
              zBool (!(z1 (π_op0 (opRelList T)[idx].2.1 1 i))) -
            zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (!(z1 (π_op0 0 1 i))))) +
        (∑ i : Fin n_len, ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
          (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
              zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
            zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i)))) =
        0 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun _ _ => (Finset.sum_add_distrib).symm)]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero (fun idx _ => ?_)
      have hpt : ∀ i, ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (!(z1 (π_op0 (opRelList T)[idx].2.1 1 i))) -
          zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (!(z1 (π_op0 0 1 i)))) +
          ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
          zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i))) =
          ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) -
            zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i))) := fun i => by
        rw [hnot, hnot]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hbi1 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].1 0) (fun j => zBool (z0 j))).symm
      have hbi2 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].2.2 0) (fun j => zBool (z0
          j))).symm
      rw [← hbi1, ← hbi2, sub_self, mul_zero]
    have hdiag :
        (∑ i : Fin n_len, ∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
          (zBool (z0 (π_op0 u.1 0 i)) * zBool (!(z2 (π_op0 u.1 2 i))) -
            zBool (z0 (π_op0 0 0 i)) * zBool (!(z2 (π_op0 0 2 i))))) +
        (∑ i : Fin n_len, ∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
          (zBool (z0 (π_op0 u.1 0 i)) * zBool (z2 (π_op0 u.1 2 i)) -
            zBool (z0 (π_op0 0 0 i)) * zBool (z2 (π_op0 0 2 i)))) = 0 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun _ _ => (Finset.sum_add_distrib).symm)]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero (fun u _ => ?_)
      have hpt : ∀ i, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
            (zBool (z0 (π_op0 u.1 0 i)) * zBool (!(z2 (π_op0 u.1 2 i))) -
              zBool (z0 (π_op0 0 0 i)) * zBool (!(z2 (π_op0 0 2 i)))) +
          ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
            (zBool (z0 (π_op0 u.1 0 i)) * zBool (z2 (π_op0 u.1 2 i)) -
              zBool (z0 (π_op0 0 0 i)) * zBool (z2 (π_op0 0 2 i))) =
          ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
            (zBool (z0 (π_op0 u.1 0 i)) - zBool (z0 (π_op0 0 0 i))) := fun i => by
        rw [hnot, hnot]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hbi1 := (Equiv.sum_comp (π_op0 u.1 0) (fun j => zBool (z0 j))).symm
      have hbi2 := (Equiv.sum_comp (π_op0 0 0) (fun j => zBool (z0 j))).symm
      rw [← hbi1, ← hbi2, sub_self, mul_zero]
    have hcol :
        (∑ i : Fin n_len, ∑ rc : Fin P.mWords × Fin 3,
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                (zBool (!(z1 (π_op0 (wordNameIdx T rc.1.1) 1 i))) -
                  zBool (!(z2 (π_op0 (wordNameIdx T rc.1.1) 2 i)))) -
              (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 0 0 i)) *
                (zBool (!(z1 (π_op0 0 1 i))) - zBool (!(z2 (π_op0 0 2 i)))))) +
        (∑ i : Fin n_len, ∑ rc : Fin P.mWords × Fin 3,
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
                  zBool (z2 (π_op0 (wordNameIdx T rc.1.1) 2 i))) -
              (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 0 0 i)) *
                (zBool (z1 (π_op0 0 1 i)) - zBool (z2 (π_op0 0 2 i))))) = 0 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun _ _ => (Finset.sum_add_distrib).symm)]
      exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by
        rw [hnot, hnot, hnot, hnot]; ring))
    simp only [Fin.getElem_fin] at hrel
    rw [hrel, hdiag, hcol]; ring
  linarith

private lemma permTest_step4_FP_bounds (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ) (ν : ℝ)
    (hDZ_C_le : ∀ z0 z1 z2 : Fin n_len → Bool,
      ((ptDFail T P j_i).card : ℝ) + ptZFn T P π_op3 j_i z0 +
        ptCFn T P π_op3 j_i z0 z1 z2 ≤ (n_len : ℝ) * ν) :
    (∀ z0, ((ptDFail T P j_i).card : ℝ) + ptZFn T P π_op3 j_i z0 ≤ (n_len : ℝ) * ν) ∧
    (∀ z0 z1 z2, |ptCFn T P π_op3 j_i z0 z1 z2| ≤ (n_len : ℝ) * ν) ∧
    (((ptDFail T P j_i).card : ℝ) ≤ (n_len : ℝ) * ν) ∧
    (((ptFPSet T P π_op3 j_i).card : ℝ) ≤ 2 * (n_len : ℝ) * ν) := by
  classical
  let π_op0 := ptP0 P π_op3
  let zBool := ptZB
  let D_fail_set := ptDFail T P j_i
  let D_fail : ℝ := (D_fail_set.card : ℝ)
  let Z_fn := ptZFn T P π_op3 j_i
  let C_fn := ptCFn T P π_op3 j_i
  have hC_neg : ∀ z0 z1 z2,
      ptCFn T P π_op3 j_i z0 (fun i => !(z1 i)) (fun i => !(z2 i)) =
        - ptCFn T P π_op3 j_i z0 z1 z2 :=
    fun z0 z1 z2 => permTest_step4_C_neg T P π_op3 j_i z0 z1 z2
  have hDZ_le : ∀ z0, D_fail + Z_fn z0 ≤ (n_len : ℝ) * ν := fun z0 => by
    have h1 := hDZ_C_le z0 (fun _ => false) (fun _ => false)
    have h2 := hDZ_C_le z0 (fun i => !false) (fun i => !false)
    rw [hC_neg] at h2; linarith
  have hC_abs : ∀ z0 z1 z2, |C_fn z0 z1 z2| ≤ (n_len : ℝ) * ν := fun z0 z1 z2 => by
    have h1 := hDZ_C_le z0 z1 z2
    have h2 := hDZ_C_le z0 (fun i => !(z1 i)) (fun i => !(z2 i))
    rw [hC_neg] at h2
    have hDnn : 0 ≤ D_fail := Nat.cast_nonneg _
    have hZnn : 0 ≤ Z_fn z0 := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun r _ => by
      split_ifs <;> positivity))
    dsimp [C_fn]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hDfail_le : D_fail ≤ (n_len : ℝ) * ν := by
    have h1 := hDZ_le (fun _ => false)
    have hZ0 : Z_fn (fun _ => false) = 0 := Finset.sum_eq_zero (fun _ _ =>
      Finset.sum_eq_zero (fun _ _ => by split_ifs <;> simp [ptZB]))
    linarith
  let FalsePosSet : Finset (Fin n_len) := Finset.univ.filter (fun k =>
    ∃ r : Fin P.mWords, colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k)
  have hFP_le : (FalsePosSet.card : ℝ) ≤ 2 * (n_len : ℝ) * ν := by
    let pZ0 : (Fin n_len → Bool) → ℝ := fun _ => 1 / ((2 ^ n_len : ℕ) : ℝ)
    have hpZ0 : IsProbDist pZ0 := ⟨fun _ => by positivity, by simp [pZ0]⟩
    have havg_Z := Finset.sum_le_sum (s := Finset.univ)
      (fun z0 _ => mul_le_mul_of_nonneg_left (hDZ_le z0) (hpZ0.1 z0))
    simp_rw [mul_add, Finset.sum_add_distrib] at havg_Z
    rw [(Finset.sum_mul _ _ _).symm, (Finset.sum_mul _ _ _).symm, hpZ0.2, one_mul,
      one_mul] at havg_Z
    have hDnn : 0 ≤ D_fail := Nat.cast_nonneg _
    have hZ_avg_le : (∑ z0 : Fin n_len → Bool, pZ0 z0 * Z_fn z0) ≤ (n_len : ℝ) * ν := by linarith
    have hZ_expand : (∑ z0 : Fin n_len → Bool, pZ0 z0 * Z_fn z0) =
        ∑ k : Fin n_len, ∑ r : Fin P.mWords,
          (if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
            then (1 / 2 : ℝ) else 0) := by
      dsimp [Z_fn, ptZFn]
      rw [show ptP0 P π_op3 = π_op0 from rfl, show ptZB = zBool from rfl]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hcb : colorMatchBit (j_i k) r.1 = true
      · by_cases hne : π_op0 (wordNameIdx T r.1) 0 k ≠ k
        · have hrhs : (if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
              then (1 / 2 : ℝ) else 0) = 1 / 2 := by split_ifs <;> tauto
          have hlhs : (∑ z0, pZ0 z0 * if colorMatchBit (j_i k) r.1 = true then
              (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) - zBool (z0 k)) ^ 2 else 0) =
              ∑ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) - zBool (z0 k)) ^ 2 :=
            Finset.sum_congr rfl (fun z0 _ => by simp only [hcb, ↓reduceIte])
          rw [hlhs, hrhs]
          let eF : (Fin n_len → Bool) ≃ (Fin n_len → Bool) :=
            { toFun := fun z => Function.update z k (!(z k))
              invFun := fun z => Function.update z k (!(z k))
              left_inv := fun z => by ext j; by_cases hj : j = k <;> simp [hj]
              right_inv := fun z => by ext j; by_cases hj : j = k <;> simp [hj] }
          have hcompl : (∑ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (z0 k)) ^ 2) +
              (∑ z0, pZ0 z0 * (zBool (eF z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
                  zBool (eF z0 k)) ^ 2) = 1 := by
            rw [← Finset.sum_add_distrib]
            have h1 : ∀ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
                zBool (z0 k)) ^ 2 +
                pZ0 z0 * (zBool (eF z0 (π_op0 (wordNameIdx T r.1) 0 k)) - zBool (eF z0 k)) ^ 2 =
                    pZ0 z0 := by
              intro z0; dsimp [eF]; rw [Function.update_of_ne hne, Function.update_self]
              cases z0 (π_op0 (wordNameIdx T r.1) 0 k) <;> cases z0 k <;> simp [zBool, ptZB]
            simp_rw [h1, hpZ0.2]
          have heF_inv : ∀ z0, eF (eF z0) = z0 := eF.left_inv
          have heq_eF : (∑ z0, pZ0 z0 * (zBool (eF z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (eF z0 k)) ^ 2) = ∑ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (z0 k)) ^ 2 := by
            rw [← Equiv.sum_comp eF]; refine Finset.sum_congr rfl (fun z0 _ => by
              dsimp only [pZ0]; rw [heF_inv])
          linarith
        · have heq : π_op0 (wordNameIdx T r.1) 0 k = k := not_not.mp hne
          have hrhs : (if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
              then (1 / 2 : ℝ) else 0) = 0 := by split_ifs <;> tauto
          rw [hrhs]
          exact Finset.sum_eq_zero (fun _ _ => by simp [hcb, heq])
      · have hf : colorMatchBit (j_i k) r.1 = false := Bool.eq_false_iff.mpr hcb
        simp [hf]
    rw [hZ_expand] at hZ_avg_le
    have hsub : (1 / 2 : ℝ) * (FalsePosSet.card : ℝ) ≤ ∑ k : Fin n_len, ∑ r : Fin P.mWords,
        if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
          then (1 / 2 : ℝ) else 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ FalsePosSet)]
      have hpt : ∀ k ∈ FalsePosSet, (1 / 2 : ℝ) ≤ ∑ r : Fin P.mWords,
          if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
            then (1 / 2 : ℝ) else 0 := fun k hk => by
        obtain ⟨r0, hr0⟩ := (Finset.mem_filter.mp hk).2
        have hle := Finset.single_le_sum
          (f := fun r : Fin P.mWords =>
            if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
              then (1 / 2 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
        simpa [hr0] using hle
      have hnn : 0 ≤ ∑ k ∈ Finset.univ \ FalsePosSet, ∑ r : Fin P.mWords,
          if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
            then (1 / 2 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      have hsum_fp := Finset.sum_le_sum hpt
      simp only [Finset.sum_const, nsmul_eq_mul, mul_comm _ (1 / 2 : ℝ)] at hsum_fp
      linarith
    linarith
  exact ⟨hDZ_le, hC_abs, hDfail_le, hFP_le⟩

private lemma permTest_step4_rowSum_L1 (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ) (ν : ℝ)
    (hC_abs : ∀ z0 z1 z2, |ptCFn T P π_op3 j_i z0 z1 z2| ≤ (n_len : ℝ) * ν) :
    (∀ z1 k m, m < (opRelList T).length + P.nOps + 3 * P.mWords →
      ptCRow T P π_op3 j_i z1 k m = -1 ∨ ptCRow T P π_op3 j_i z1 k m = 0 ∨
        ptCRow T P π_op3 j_i z1 k m = 1) ∧
    (∀ z0 z1 : Fin n_len → Bool,
      ptCFn T P π_op3 j_i z0 z1 (fun _ => false) =
        ∑ k : Fin n_len, ptZB (z0 k) * ptRSum T P π_op3 j_i z1 k) ∧
    (∀ z1 : Fin n_len → Bool, ∑ k : Fin n_len, |ptRSum T P π_op3 j_i z1 k| ≤
      2 * (n_len : ℝ) * ν) ∧
    (∀ z1 k, (∃ m < (opRelList T).length + P.nOps + 3 * P.mWords,
      ptCRow T P π_op3 j_i z1 k m ≠ 0) → 1 ≤ |ptRSum T P π_op3 j_i z1 k|) := by
  classical
  let π_op0 := ptP0 P π_op3
  let zBool := ptZB
  let C_fn := ptCFn T P π_op3 j_i
  let N_tot : ℕ := (opRelList T).length + P.nOps + 3 * P.mWords
  let c_row := ptCRow T P π_op3 j_i
  let rowSum := ptRSum T P π_op3 j_i
  have hC_abs : ∀ z0 z1 z2, |C_fn z0 z1 z2| ≤ (n_len : ℝ) * ν := hC_abs
  have hc_row_vals : ∀ z1 k m, m < N_tot → c_row z1 k m = -1 ∨ c_row z1 k m = 0 ∨ c_row z1 k m =
      1 := by
    intro z1 k m hm; dsimp only [N_tot] at hm; dsimp [c_row, ptCRow]
    rw [show ptP0 P π_op3 = π_op0 from rfl]
    by_cases h1 : m < (opRelList T).length
    · simp only [h1, ↓reduceDIte]; split_ifs <;> norm_num
    · by_cases h2 : m < (opRelList T).length + P.nOps
      · simp only [h1, h2, ↓reduceDIte]; right; left; rfl
      · by_cases h3 : m < (opRelList T).length + P.nOps + 3 * P.mWords
        · simp only [h1, h2, h3, ↓reduceDIte]; split_ifs <;> norm_num
        · exfalso; exact h3 hm
  have hC_rowSum : ∀ z0 z1 : Fin n_len → Bool,
      C_fn z0 z1 (fun _ => false) = ∑ k : Fin n_len, zBool (z0 k) * rowSum z1 k := by
    intro z0 z1
    have hz20 : zBool false = 0 := rfl
    dsimp [C_fn, ptCFn]
    rw [show ptP0 P π_op3 = π_op0 from rfl, show ptZB = zBool from rfl]
    simp only [hz20, sub_zero, mul_zero, Finset.sum_const_zero, add_zero]
    have hrel_eq : (∑ i : Fin n_len, ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
          zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i)))) =
        ∑ k : Fin n_len, zBool (z0 k) * ∑ m ∈ Finset.range (opRelList T).length,
          ((2 ^ m : ℕ) : ℝ) * (c_row z1 k m : ℝ) := by
      rw [Finset.sum_comm]
      have hidx : ∀ idx : Fin (opRelList T).length,
          (∑ i : Fin n_len, ((2 ^ idx.1 : ℕ) : ℝ) *
            (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
                zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
              zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i)))) =
          ∑ k : Fin n_len, zBool (z0 k) * (((2 ^ idx.1 : ℕ) : ℝ) * (c_row z1 k idx.1 : ℝ)) := by
        intro idx; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hπ01 : π_op0 0 1 = 1 := by simp [π_op0, ptP0]
        have h1 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].1 0).symm (fun i =>
          ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i))))).symm
        have h2 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].2.2 0).symm (fun i =>
          ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) *
            zBool (z1 (π_op0 0 1 i))))).symm
        rw [h1, h2, hπ01]
        simp only [Equiv.apply_symm_apply, Equiv.Perm.one_apply]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [c_row, ptCRow]; rw [show ptP0 P π_op3 = π_op0 from rfl]
        simp only [idx.2, ↓reduceDIte]
        have hz_c : ∀ b : Bool, zBool b = if b = true then (1 : ℝ) else 0 := fun b => by
          cases b <;> simp [zBool, ptZB]
        push_cast; rw [← hz_c, ← hz_c]; ring
      simp_rw [hidx]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    have hcol_eq : (∑ i : Fin n_len, ∑ rc : Fin P.mWords × Fin 3,
        ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
          ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
              zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
            (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 0 0 i)) * zBool (z1 (π_op0 0 1 i)))) =
        ∑ k : Fin n_len, zBool (z0 k) * ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) *
            (c_row z1 k ((opRelList T).length + P.nOps + t) : ℝ) := by
      rw [Finset.sum_comm]
      have hrc : ∀ rc : Fin P.mWords × Fin 3,
          (∑ i : Fin n_len, ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 +
              rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
              (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 0 0 i)) * zBool (z1 (π_op0 0 1 i)))) =
          ∑ k : Fin n_len, zBool (z0 k) *
            (((2 ^ ((opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)) : ℕ) : ℝ) *
              (c_row z1 k ((opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)) : ℝ)) := by
        intro rc; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hπ00 : π_op0 0 0 = 1 := by simp [π_op0, ptP0]
        have hπ01 : π_op0 0 1 = 1 := by simp [π_op0, ptP0]
        have h1 := (Equiv.sum_comp (π_op0 (wordNameIdx T rc.1.1) 0).symm (fun i =>
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
              zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i))))).symm
        rw [h1, hπ00, hπ01]
        simp only [Equiv.apply_symm_apply, Equiv.Perm.one_apply]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
        let m := (opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)
        have hm1 : ¬ m < (opRelList T).length := by omega
        have hm2 : ¬ m < (opRelList T).length + P.nOps := by omega
        have hm3 : m < N_tot := by dsimp [m, N_tot]; have := rc.1.2; have := rc.2.2; omega
        have hdiv : (m - ((opRelList T).length + P.nOps)) / 3 = rc.1.1 := by
          dsimp [m]; have := rc.2.2
          rw [Nat.add_sub_cancel_left, add_comm,
            Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt rc.2.2, zero_add]
        have hmod : (⟨(m - ((opRelList T).length + P.nOps)) % 3,
            Nat.mod_lt _ (by omega)⟩ : Fin 3) = rc.2 := by
          ext; dsimp [m]; rw [Nat.add_sub_cancel_left, add_comm,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rc.2.2]
        dsimp only [m] at hm1 hm2 hm3 hdiv hmod
        dsimp only [N_tot] at hm3; dsimp [c_row, ptCRow]
        rw [show ptP0 P π_op3 = π_op0 from rfl]
        simp only [hm1, hm2, hm3]
        rw [hdiv, hmod]
        have hz_c : ∀ b : Bool, zBool b = if b = true then (1 : ℝ) else 0 := fun b => by
          cases b <;> simp [zBool, ptZB]
        push_cast; rw [← hz_c, ← hz_c]
        rw [Nat.add_assoc ((opRelList T).length + P.nOps) (3 * rc.1.1) rc.2.1]
        ring
      simp_rw [hrc]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.mul_sum]; refine congrArg (zBool (z0 k) * ·) ?_
      rw [Fintype.sum_prod_type]; dsimp only
      have hind : ∀ (m_cnt : ℕ) (f : ℕ → ℝ),
          (∑ r : Fin m_cnt, ∑ c : Fin 3, f (3 * r.1 + c.1)) =
            ∑ t ∈ Finset.range (3 * m_cnt), f t := fun m_cnt f => by
        induction m_cnt with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]; simp_rw [Fin.val_castSucc]
          rw [ih, Fin.sum_univ_three]
          have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
          rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [Fin.val_last]
          have h0 : (0 : Fin 3).1 = 0 := rfl
          have h1 : (1 : Fin 3).1 = 1 := rfl
          have h2 : (2 : Fin 3).1 = 2 := rfl
          rw [h0, h1, h2, add_zero, show 3 * k + 2 = 3 * k + 1 + 1 from rfl]; ring
      exact hind P.mWords (fun t => ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) *
        (c_row z1 k ((opRelList T).length + P.nOps + t) : ℝ))
    have hrow_split : ∀ k, rowSum z1 k =
        (∑ m ∈ Finset.range (opRelList T).length, ((2 ^ m : ℕ) : ℝ) * (c_row z1 k m : ℝ)) +
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) *
            (c_row z1 k ((opRelList T).length + P.nOps + t) : ℝ) := fun k => by
      dsimp [rowSum, ptRSum, N_tot]
      rw [show ptCRow T P π_op3 j_i = c_row from rfl]
      rw [Finset.sum_range_add, Finset.sum_range_add]
      have hmid : ∑ t ∈ Finset.range P.nOps,
          ((2 ^ ((opRelList T).length + t) : ℕ) : ℝ) *
            (c_row z1 k ((opRelList T).length + t) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun t ht => by
          have ht' := Finset.mem_range.mp ht
          have h1 : ¬ ((opRelList T).length + t < (opRelList T).length) := by omega
          have h2 : (opRelList T).length + t < (opRelList T).length + P.nOps := by omega
          simp [c_row, ptCRow, h1, h2])
      rw [hmid, add_zero]
    simp only [Fin.getElem_fin] at hrel_eq
    rw [Finset.sum_add_distrib, hrel_eq, hcol_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by rw [← mul_add, ← hrow_split])
  have hrow_L1 : ∀ z1 : Fin n_len → Bool, ∑ k : Fin n_len, |rowSum z1 k| ≤ 2 * (n_len : ℝ) *
      ν := by
    intro z1
    let zPos : Fin n_len → Bool := fun k => decide (0 ≤ rowSum z1 k)
    let zNeg : Fin n_len → Bool := fun k => decide (rowSum z1 k < 0)
    have hp := (abs_le.mp (hC_abs zPos z1 (fun _ => false))).2
    have hn' := (abs_le.mp (hC_abs zNeg z1 (fun _ => false))).1
    rw [hC_rowSum] at hp hn'
    have hsum_eq : (∑ k : Fin n_len, zBool (zPos k) * rowSum z1 k) -
        (∑ k : Fin n_len, zBool (zNeg k) * rowSum z1 k) = ∑ k : Fin n_len, |rowSum z1 k| := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases h0 : 0 ≤ rowSum z1 k
      · have hn0 : ¬ rowSum z1 k < 0 := not_lt.mpr h0
        simp [zPos, zNeg, h0, hn0, zBool, ptZB, abs_of_nonneg h0]
      · have hlt : rowSum z1 k < 0 := lt_of_not_ge h0
        have hzP : zPos k = false := by simp only [zPos, decide_eq_false_iff_not]; exact h0
        have hzN : zNeg k = true := by simp only [zNeg, decide_eq_true_eq]; exact hlt
        rw [hzP, hzN]; dsimp [zBool, ptZB]
        rw [abs_of_neg hlt]; ring
    linarith
  have hrow_nz : ∀ z1 k, (∃ m < N_tot, c_row z1 k m ≠ 0) → 1 ≤ |rowSum z1 k| := by
    intro z1 k ⟨m0, hm0, hnz⟩
    have hne0 : rowSum z1 k ≠ 0 := fun h0 =>
      hnz (permTest_binary_power_zero_row N_tot (c_row z1 k) (hc_row_vals z1 k) h0 m0 hm0)
    let rZ : ℤ := ∑ m ∈ Finset.range N_tot, (2 : ℤ) ^ m * c_row z1 k m
    have hrZ_eq : (rZ : ℝ) = rowSum z1 k := by
      dsimp [rZ, N_tot, rowSum, ptRSum]
      rw [show ptCRow T P π_op3 j_i = c_row from rfl]; push_cast; rfl
    have hrZ_ne : rZ ≠ 0 := fun h => hne0 (by rw [← hrZ_eq, h]; simp)
    have habs : (1 : ℤ) ≤ |rZ| := Int.one_le_abs hrZ_ne
    rw [← hrZ_eq]; exact_mod_cast habs
  exact ⟨hc_row_vals, hC_rowSum, hrow_L1, hrow_nz⟩

private lemma permTest_step4_MFP_and_rel (T : PermTest) (P : CompilerParams) {n_len : ℕ}
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (j_i : Fin n_len → ℕ) (ν : ℝ)
    (hrow_L1 : ∀ z1 : Fin n_len → Bool, ∑ k : Fin n_len, |ptRSum T P π_op3 j_i z1 k| ≤
      2 * (n_len : ℝ) * ν)
    (hrow_nz : ∀ z1 k, (∃ m < (opRelList T).length + P.nOps + 3 * P.mWords,
      ptCRow T P π_op3 j_i z1 k m ≠ 0) → 1 ≤ |ptRSum T P π_op3 j_i z1 k|) :
    ((ptMFPSet T P π_op3 j_i).card : ℝ) ≤ 2 * (n_len : ℝ) * ν ∧
    ∀ idx : Fin (opRelList T).length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        ptP0 P π_op3 (opRelList T)[idx].2.1 1 ((ptP0 P π_op3 (opRelList T)[idx].1 0).symm k) ≠
          (ptP0 P π_op3 (opRelList T)[idx].2.2 0).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν := by
  classical
  let π_op0 := ptP0 P π_op3
  let N_tot : ℕ := (opRelList T).length + P.nOps + 3 * P.mWords
  let c_row := ptCRow T P π_op3 j_i
  let rowSum := ptRSum T P π_op3 j_i
  have hrow_L1 : ∀ z1 : Fin n_len → Bool, ∑ k : Fin n_len, |rowSum z1 k| ≤ 2 * (n_len : ℝ) * ν :=
    hrow_L1
  have hrow_nz : ∀ z1 k, (∃ m < N_tot, c_row z1 k m ≠ 0) → 1 ≤ |rowSum z1 k| := hrow_nz
  let MissedFPSet : Finset (Fin n_len) := Finset.univ.filter (fun k =>
    ∃ r : Fin P.mWords, (π_op0 (wordNameIdx T r.1) 0).symm k = k ∧ colorMatchBit (j_i k) r.1 =
        false)
  have hMFP_le : (MissedFPSet.card : ℝ) ≤ 2 * (n_len : ℝ) * ν := by
    have hpt : ∀ k ∈ MissedFPSet, (1 : ℝ) ≤ |rowSum (fun _ => true) k| := by
      intro k hk; obtain ⟨r, hfix, hcb⟩ := (Finset.mem_filter.mp hk).2
      let d : Fin 3 := (colorPairAt (j_i k) r.1).1
      let m0 : ℕ := (opRelList T).length + P.nOps + 3 * r.1 + d.1
      have hm3 : m0 < N_tot := by dsimp [m0, N_tot]; have := r.2; have := d.2; omega
      refine hrow_nz (fun _ => true) k ⟨m0, hm3, ?_⟩
      have hm1 : ¬ m0 < (opRelList T).length := by omega
      have hm2 : ¬ m0 < (opRelList T).length + P.nOps := by omega
      have hm0_sub : m0 - ((opRelList T).length + P.nOps) = d.1 + 3 * r.1 := by
        dsimp [m0]; omega
      have hdiv : (m0 - ((opRelList T).length + P.nOps)) / 3 = r.1 := by
        rw [hm0_sub, Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt d.2, zero_add]
      have hmod : (⟨(m0 - ((opRelList T).length + P.nOps)) % 3,
          Nat.mod_lt _ (by omega)⟩ : Fin 3) = d := by
        ext; dsimp only; rw [hm0_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.2]
      dsimp only [N_tot] at hm3; dsimp [c_row, ptCRow]
      rw [show ptP0 P π_op3 = π_op0 from rfl]
      simp only [hm1, hm2, hm3]
      rw [hdiv, hmod, hfix]
      have hne_p : (colorPairAt (j_i k) r.1).2 ≠ d := by
        intro h; apply Bool.eq_false_iff.mp hcb
        unfold colorMatchBit; rw [decide_eq_true_eq]; exact h.symm
      have heq_p : (colorPairAt (j_i k) r.1).1 = d := rfl
      simp only [hne_p, heq_p, ↓reduceIte]; norm_num
    calc (MissedFPSet.card : ℝ)
        = ∑ _k ∈ MissedFPSet, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ MissedFPSet, |rowSum (fun _ => true) k| :=
          Finset.sum_le_sum (fun k hk => hpt k hk)
      _ ≤ ∑ k : Fin n_len, |rowSum (fun _ => true) k| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ 2 * (n_len : ℝ) * ν := hrow_L1 _
  have hrel_disagree : ∀ idx : Fin (opRelList T).length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k) ≠
          (π_op0 (opRelList T)[idx].2.2 0).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν := by
    intro idx
    let S := Finset.univ.filter (fun k : Fin n_len =>
      π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k) ≠
        (π_op0 (opRelList T)[idx].2.2 0).symm k)
    let pZ1 : (Fin n_len → Bool) → ℝ := fun _ => 1 / ((2 ^ n_len : ℕ) : ℝ)
    have hpZ1 : IsProbDist pZ1 := ⟨fun _ => by positivity, by simp [pZ1]⟩
    have havg := Finset.sum_le_sum (s := Finset.univ)
      (fun z1 _ => mul_le_mul_of_nonneg_left (hrow_L1 z1) (hpZ1.1 z1))
    rw [(Finset.sum_mul _ _ _).symm, hpZ1.2, one_mul] at havg
    have hswap : (∑ z1 : Fin n_len → Bool, pZ1 z1 * ∑ k : Fin n_len, |rowSum z1 k|) =
        ∑ k : Fin n_len, ∑ z1 : Fin n_len → Bool, pZ1 z1 * |rowSum z1 k| := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap] at havg
    have hhalf : ∀ k ∈ S, (1 / 2 : ℝ) ≤ ∑ z1 : Fin n_len → Bool, pZ1 z1 * |rowSum z1 k| := by
      intro k hk
      have hne : π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k) ≠
          (π_op0 (opRelList T)[idx].2.2 0).symm k := (Finset.mem_filter.mp hk).2
      let pA := π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k)
      let pB := (π_op0 (opRelList T)[idx].2.2 0).symm k
      have hge : ∀ z1, (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) ≤ |rowSum z1 k| := fun z1 => by
        by_cases hneq : z1 pA ≠ z1 pB
        · have hite : (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) = 1 := by
            split_ifs; rfl
          rw [hite]; refine hrow_nz z1 k ⟨idx.1, by omega, ?_⟩
          dsimp [c_row, ptCRow]; rw [show ptP0 P π_op3 = π_op0 from rfl]
          simp only [idx.2, ↓reduceDIte]
          dsimp [pA, pB] at hneq
          cases hA : z1 (π_op0 (opRelList T)[idx].2.1 1
              ((π_op0 (opRelList T)[idx].1 0).symm k)) <;>
            cases hB : z1 ((π_op0 (opRelList T)[idx].2.2 0).symm k)
          · exact absurd (hA.trans hB.symm) hneq
          · simp only [↓reduceIte]; norm_num
          · simp only [↓reduceIte]; norm_num
          · exact absurd (hA.trans hB.symm) hneq
        · simp [hneq]
      have hprob_half : (∑ z1 : Fin n_len → Bool, pZ1 z1 *
          (if z1 pA ≠ z1 pB then (1 : ℝ) else 0)) =
          1 / 2 := by
        let eF : (Fin n_len → Bool) ≃ (Fin n_len → Bool) :=
          { toFun := fun z => Function.update z pA (!(z pA))
            invFun := fun z => Function.update z pA (!(z pA))
            left_inv := fun z => by ext j; by_cases hj : j = pA <;> simp [hj]
            right_inv := fun z => by ext j; by_cases hj : j = pA <;> simp [hj] }
        have hcompl : (∑ z1, pZ1 z1 * (if z1 pA ≠ z1 pB then (1 : ℝ) else 0)) +
            (∑ z1, pZ1 z1 * (if eF z1 pA ≠ eF z1 pB then (1 : ℝ) else 0)) = 1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ z1, pZ1 z1 * (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) +
              pZ1 z1 * (if eF z1 pA ≠ eF z1 pB then (1 : ℝ) else 0) = pZ1 z1 := fun z1 => by
            have hp_ne : pB ≠ pA := Ne.symm hne
            dsimp [eF]; simp only [Function.update_self, Function.update_of_ne hp_ne]
            cases z1 pA <;> cases z1 pB <;> simp
          simp_rw [h1, hpZ1.2]
        have heF_inv : ∀ z1, eF (eF z1) = z1 := eF.left_inv
        have heq_f : (∑ z1, pZ1 z1 * (if eF z1 pA ≠ eF z1 pB then (1 : ℝ) else 0)) =
            ∑ z1, pZ1 z1 * (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) := by
          rw [← Equiv.sum_comp eF]; refine Finset.sum_congr rfl (fun z1 _ => by
            dsimp only [pZ1]; rw [heF_inv])
        linarith
      calc (1 / 2 : ℝ) = _ := hprob_half.symm
        _ ≤ _ := Finset.sum_le_sum (s := Finset.univ)
            (fun z1 _ => mul_le_mul_of_nonneg_left (hge z1) (hpZ1.1 z1))
    have hsum_S : (1 / 2 : ℝ) * (S.card : ℝ) ≤ ∑ k : Fin n_len, ∑ z1, pZ1 z1 * |rowSum z1 k| :=
      calc (1 / 2 : ℝ) * (S.card : ℝ) = ∑ _k ∈ S, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ k ∈ S, ∑ z1, pZ1 z1 * |rowSum z1 k| := Finset.sum_le_sum hhalf
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
            Finset.sum_nonneg (fun z1 _ => mul_nonneg (hpZ1.1 z1) (abs_nonneg _)))
    linarith
  exact ⟨hMFP_le, hrel_disagree⟩

private lemma permTest_step4_letter_dis (T : PermTest) (P : CompilerParams)
    {n_len : ℕ} (hn_pos : 0 < n_len)
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (ν : ℝ) (hν_nn : 0 ≤ ν)
    (hrel_disagree : ∀ idx : Fin (opRelList T).length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        ptP0 P π_op3 (opRelList T)[idx].2.1 1 ((ptP0 P π_op3 (opRelList T)[idx].1 0).symm k) ≠
          (ptP0 P π_op3 (opRelList T)[idx].2.2 0).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν) :
    (∀ u v w, (u, v, w) ∈ opRelList T →
      ((Finset.univ.filter (fun k : Fin n_len =>
        (ptP0 P π_op3 u 0).symm k ≠
          (ptP0 P π_op3 v 1).symm ((ptP0 P π_op3 w 0).symm k))).card : ℝ) ≤
        4 * (n_len : ℝ) * ν) ∧
    (∀ z : ℤ, ((Finset.univ.filter (fun k : Fin n_len =>
      (ptP0 P π_op3 (letterNameIdx T.numGens z) 1).symm k ≠
        evalLetter (FinitePermModel.mk n_len hn_pos
          (fun s => (ptP0 P π_op3 (1 + s.1) 0).symm) : FinitePermModel T).gens z k)).card : ℝ) ≤
      12 * (n_len : ℝ) * ν) := by
  classical
  let π_op0 := ptP0 P π_op3
  let M_fin : FinitePermModel T := ⟨n_len, hn_pos, fun s => (π_op0 (1 + s.1) 0).symm⟩
  have hrel_disagree : ∀ idx : Fin (opRelList T).length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k) ≠
          (π_op0 (opRelList T)[idx].2.2 0).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν :=
    hrel_disagree
  have hmem_opRel : ∀ u v w, (u, v, w) ∈ opRelList T →
      ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k))).card : ℝ) ≤
        4 * (n_len : ℝ) * ν := by
    intro u v w hmem
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem.mp hmem
    have h1 := hrel_disagree ⟨idx, hidx.1⟩
    simp only [Fin.getElem_fin] at h1
    have hiff : ∀ k : Fin n_len, ((π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k)) ↔
        (π_op0 v 1 ((π_op0 u 0).symm k) ≠ (π_op0 w 0).symm k) := fun k => by
      constructor <;> intro h h0
      · apply h; rw [← h0, Equiv.symm_apply_apply]
      · apply h; exact congrArg (π_op0 v 1) h0 |>.trans (Equiv.apply_symm_apply _ _)
    have hrew : (Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k))) =
        Finset.univ.filter (fun k : Fin n_len =>
          π_op0 ((opRelList T)[idx]'hidx.1).2.1 1
            ((π_op0 ((opRelList T)[idx]'hidx.1).1 0).symm k) ≠
            (π_op0 ((opRelList T)[idx]'hidx.1).2.2 0).symm k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      have heq := hidx.2; rw [heq]
    rw [hrew]; exact h1
  have hid_u : ∀ u < totalOps T, ((Finset.univ.filter (fun k : Fin n_len =>
      (π_op0 u 0).symm k ≠ (π_op0 u 1).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν := by
    intro u hu
    have hmem : (u, u, 0) ∈ opRelList T := by
      unfold opRelList opRelListRep
      have hlen_eq : (T.words.map (List.map intToIntRep)).map List.length =
          T.words.map List.length := by
        rw [List.map_map]; exact List.map_congr_left (fun _ _ => List.length_map _)
      rw [hlen_eq]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨u, by simpa [totalOps] using hu, rfl⟩)
    have h1 := hmem_opRel u u 0 hmem
    have h0 : (π_op0 0 0).symm = 1 := by
      rw [show π_op0 0 0 = 1 from by simp [π_op0, ptP0]]; rfl
    simpa [h0] using h1
  have hletter_dis : ∀ z : ℤ, ((Finset.univ.filter (fun k : Fin n_len =>
      (π_op0 (letterNameIdx T.numGens z) 1).symm k ≠ evalLetter M_fin.gens z k)).card : ℝ) ≤
      12 * (n_len : ℝ) * ν := by
    intro z
    by_cases h0 : z = 0 ∨ T.numGens < z.natAbs
    · have hl : letterNameIdx T.numGens z = 0 := by
        unfold letterNameIdx letterNameIdxRep; cases z with
        | ofNat n =>
          rcases eq_or_ne n 0 with rfl | hn0
          · rfl
          have hgt : T.numGens < n := by
            rcases h0 with h | h
            · exact absurd (Int.ofNat.inj h) hn0
            · exact h
          have hn_gt : ¬ n ≤ T.numGens := by omega
          simp only [intToIntRep, hn0, hn_gt, ↓reduceIte]
        | negSucc n =>
          have hgt : T.numGens < n + 1 := by
            rcases h0 with h | h
            · exact absurd h (Int.negSucc_ne_zero n)
            · simp only [Int.natAbs_negSucc] at h; exact h
          have hn_gt : ¬ n + 1 ≤ T.numGens := by omega
          simp only [intToIntRep, Bool.true_eq_false, hn_gt, ↓reduceIte]
      have he : evalLetter M_fin.gens z = 1 := by
        unfold evalLetter; rcases h0 with rfl | hgt
        · simp
        · have hz : z ≠ 0 := by omega
          simp only [hz, ↓reduceDIte, Nat.not_le.mpr hgt]
      have hπ0 : π_op0 0 1 = 1 := by simp [π_op0, ptP0]
      rw [hl, hπ0, he]
      have hcard0 : (Finset.univ.filter (fun k : Fin n_len =>
          (1 : Equiv.Perm (Fin n_len)).symm k ≠ (1 : Equiv.Perm (Fin n_len)) k)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun k _ => by
          intro h; exact h rfl))
      rw [hcard0, Nat.cast_zero]; positivity
    · have hz_nz : z ≠ 0 := fun h => h0 (Or.inl h)
      have hle_g : z.natAbs ≤ T.numGens := Nat.le_of_not_lt (fun h => h0 (Or.inr h))
      let s : ℕ := z.natAbs - 1
      have hs : s < T.numGens := by omega
      by_cases hpos : 0 < z
      · have hl : letterNameIdx T.numGens z = 1 + s := by
          unfold letterNameIdx letterNameIdxRep; cases z with
          | ofNat n =>
            have hn0 : n ≠ 0 := fun h => hz_nz (by subst h; rfl)
            have hle' : n ≤ T.numGens := by simpa using hle_g
            simp only [intToIntRep, hn0, hle', ↓reduceIte]; rfl
          | negSucc n => exact False.elim (not_lt.mpr (Int.negSucc_lt_zero n).le hpos)
        have he : evalLetter M_fin.gens z = M_fin.gens ⟨s, hs⟩ := by
          unfold evalLetter; simp only [hz_nz, hle_g, hpos, ↓reduceDIte, ↓reduceIte]; rfl
        rw [hl, he]; dsimp [M_fin]
        have h1 := hid_u (1 + s) (by unfold totalOps totalOpsData; omega)
        have hiff : ∀ k, ((π_op0 (1 + s) 1).symm k ≠ (π_op0 (1 + s) 0).symm k) ↔
            ((π_op0 (1 + s) 0).symm k ≠ (π_op0 (1 + s) 1).symm k) := fun k => ne_comm
        simp_rw [hiff]
        have hnn : 0 ≤ (n_len : ℝ) * ν := by positivity
        exact le_trans h1 (by linarith)
      · have hneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hz_nz
        have hl : letterNameIdx T.numGens z = 1 + T.numGens + s := by
          unfold letterNameIdx letterNameIdxRep; cases z with
          | ofNat n => exact False.elim (by change (n : ℤ) < 0 at hneg; omega)
          | negSucc n =>
            have hle' : n + 1 ≤ T.numGens := by dsimp [s] at hs; omega
            simp only [intToIntRep, Bool.true_eq_false, hle', ↓reduceIte]; rfl
        have he : evalLetter M_fin.gens z = (M_fin.gens ⟨s, hs⟩).symm := by
          unfold evalLetter; simp only [hz_nz, hle_g, hpos, ↓reduceDIte, ↓reduceIte]; rfl
        rw [hl, he]
        have hset_eq : Finset.univ.filter (fun k : Fin n_len =>
              (π_op0 (1 + T.numGens + s) 1).symm k ≠ (M_fin.gens ⟨s, hs⟩).symm k) =
            Finset.univ.filter (fun k : Fin n_len =>
              (π_op0 (1 + T.numGens + s) 1).symm k ≠ π_op0 (1 + s) 0 k) := by
          ext k; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]; dsimp [M_fin]; rfl
        rw [hset_eq]
        have hinv_mem : (0, 1 + T.numGens + s, 1 + s) ∈ opRelList T := by
          unfold opRelList opRelListRep
          simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact Or.inl (Or.inr ⟨s, hs, Or.inr rfl⟩)
        have h_inv_step : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm k) ≠ k)).card : ℝ) ≤
            4 * (n_len : ℝ) * ν := by
          have h0 := hmem_opRel 0 (1 + T.numGens + s) (1 + s) hinv_mem
          have h0_id : (π_op0 0 0).symm = 1 := by
            rw [show π_op0 0 0 = 1 from by simp [π_op0, ptP0]]; rfl
          rw [h0_id] at h0
          have hsymm : ∀ k, (k ≠ (π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm k)) ↔
              ((π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm k) ≠ k) :=
            fun k => ne_comm
          simpa [hsymm] using h0
        have h_swap_step : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (1 + T.numGens + s) 1).symm k ≠ π_op0 (1 + s) 0 k)).card : ℝ) ≤
            4 * (n_len : ℝ) * ν := by
          have hbij : (Finset.univ.filter (fun k : Fin n_len =>
              (π_op0 (1 + T.numGens + s) 1).symm k ≠ π_op0 (1 + s) 0 k)).card =
              (Finset.univ.filter (fun j : Fin n_len =>
                (π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm j) ≠ j)).card := by
            refine Finset.card_bij (fun k _ => π_op0 (1 + s) 0 k) (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.symm_apply_apply] at hk ⊢
              exact hk) (fun k1 _ k2 _ heq => (π_op0 (1 + s) 0).injective heq)
              (fun j hj => ⟨(π_op0 (1 + s) 0).symm j, by simpa using hj,
                  Equiv.apply_symm_apply _ _⟩)
          rw [hbij]; exact h_inv_step
        have hnn : 0 ≤ (n_len : ℝ) * ν := by positivity
        exact le_trans h_swap_step (by linarith)
  exact ⟨hmem_opRel, hletter_dis⟩

private lemma permTest_step4_word_dis (T : PermTest) (P : CompilerParams)
    {n_len : ℕ} (hn_pos : 0 < n_len)
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len)) (ν : ℝ) (hν_nn : 0 ≤ ν)
    (hmem_opRel : ∀ u v w, (u, v, w) ∈ opRelList T →
      ((Finset.univ.filter (fun k : Fin n_len =>
        (ptP0 P π_op3 u 0).symm k ≠
          (ptP0 P π_op3 v 1).symm ((ptP0 P π_op3 w 0).symm k))).card : ℝ) ≤
        4 * (n_len : ℝ) * ν)
    (hletter_dis : ∀ z : ℤ, ((Finset.univ.filter (fun k : Fin n_len =>
      (ptP0 P π_op3 (letterNameIdx T.numGens z) 1).symm k ≠
        evalLetter (FinitePermModel.mk n_len hn_pos
          (fun s => (ptP0 P π_op3 (1 + s.1) 0).symm) : FinitePermModel T).gens z k)).card : ℝ) ≤
      12 * (n_len : ℝ) * ν) :
    ∀ r : Fin T.words.length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        (ptP0 P π_op3 (wordNameIdx T r.1) 0).symm k ≠
          evalWord (FinitePermModel.mk n_len hn_pos
            (fun s => (ptP0 P π_op3 (1 + s.1) 0).symm) : FinitePermModel T).gens
            T.words[r] k)).card : ℝ) ≤
      16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν := by
  classical
  let π_op0 := ptP0 P π_op3
  let M_fin : FinitePermModel T := ⟨n_len, hn_pos, fun s => (π_op0 (1 + s.1) 0).symm⟩
  have hmem_opRel : ∀ u v w, (u, v, w) ∈ opRelList T →
      ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k))).card : ℝ) ≤
        4 * (n_len : ℝ) * ν := hmem_opRel
  have hletter_dis : ∀ z : ℤ, ((Finset.univ.filter (fun k : Fin n_len =>
      (π_op0 (letterNameIdx T.numGens z) 1).symm k ≠ evalLetter M_fin.gens z k)).card : ℝ) ≤
      12 * (n_len : ℝ) * ν := hletter_dis
  have hword_dis : ∀ r : Fin T.words.length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) ≤
      16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν := by
    intro r
    have hsuff : ∀ d : ℕ, d ≤ T.words[r].length →
        ((Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (suffixNameIdx T r.1 (T.words[r].length - d)) 0).symm k ≠
            evalWord M_fin.gens (T.words[r].drop (T.words[r].length - d)) k)).card : ℝ) ≤
        16 * (d : ℝ) * (n_len : ℝ) * ν := by
      intro d; induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_length, evalWord, List.foldr_nil]
        have hs0 : suffixNameIdx T r.1 T.words[r].length = 0 := by
          unfold suffixNameIdx suffixNameIdxData
          have hget : (T.words.map List.length).getD r.1 0 = T.words[r].length := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]; simp
          rw [hget]; simp only [lt_irrefl, ↓reduceIte]
        have hπ00 : π_op0 0 0 = 1 := by simp [π_op0, ptP0]
        rw [hs0, hπ00]
        have hcard0 : (Finset.univ.filter (fun k : Fin n_len =>
            (1 : Equiv.Perm (Fin n_len)).symm k ≠ (1 : Equiv.Perm (Fin n_len)) k)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun k _ => by
            intro h; exact h rfl))
        rw [hcard0, Nat.cast_zero]; positivity
      | succ d ih =>
        intro hd
        let p := T.words[r].length - (d + 1)
        have hp_lt : p < T.words[r].length := by omega
        have hdrop : T.words[r].drop p = T.words[r][p] :: T.words[r].drop (p + 1) :=
          List.drop_eq_getElem_cons hp_lt
        have hstep_mem : (suffixNameIdx T r.1 p, letterNameIdx T.numGens T.words[r][p],
            suffixNameIdx T r.1 (p + 1)) ∈ opRelList T := by
          unfold opRelList opRelListRep suffixNameIdx
          simp only [List.mem_append, List.mem_flatMap, List.mem_range]
          refine Or.inr ⟨r.1, by rw [List.length_map]; exact r.2, ?_⟩
          rw [List.mem_map]; refine ⟨p, List.mem_range.mpr ?_, ?_⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]
            simpa using hp_lt
          have hw1 : (T.words.map (List.map intToIntRep)).getD r.1 [] =
              T.words[r].map intToIntRep := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]
            rfl
          have hw : ((T.words.map (List.map intToIntRep)).getD r.1 []).getD p (false, 0) =
              intToIntRep T.words[r][p] := by
            rw [hw1, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hp_lt]
            rfl
          have hlen_eq : (T.words.map (List.map intToIntRep)).map List.length =
              T.words.map List.length := by
            rw [List.map_map]; exact List.map_congr_left (fun _ _ => List.length_map _)
          rw [hw, hlen_eq]; rfl
        have h_rel := hmem_opRel _ _ _ hstep_mem
        have h_let := hletter_dis T.words[r][p]
        have h_ih := ih (by omega)
        have hp1_eq : T.words[r].length - d = p + 1 := by
          have h1 : 1 ≤ T.words[r.1].length - d := Nat.sub_pos_of_lt hd
          dsimp [p]; rw [← Nat.sub_sub, Nat.sub_add_cancel h1]
        rw [hp1_eq] at h_ih
        have h_tri : ∀ k : Fin n_len,
            ((π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠ evalWord M_fin.gens (T.words[r].drop p)
                k) →
            ((π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              (π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm
                ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k)) ∨
            ((π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm
                ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k) ≠
              evalLetter M_fin.gens T.words[r][p]
                ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k)) ∨
            ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop (p + 1)) k) := by
          intro k hne; by_contra hno; apply hne
          have h1 := not_not.mp (not_or.mp hno).1
          have h2 := not_not.mp (not_or.mp (not_or.mp hno).2).1
          have h3 := not_not.mp (not_or.mp (not_or.mp hno).2).2
          rw [hdrop, evalWord, List.foldr_cons]; exact h1.trans (h2.trans (congrArg _ h3))
        let S1 := Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
            (π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm
              ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k))
        let S2 := Finset.univ.filter (fun j : Fin n_len =>
          (π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm j ≠
            evalLetter M_fin.gens T.words[r][p] j)
        let S2' := S2.image (π_op0 (suffixNameIdx T r.1 (p + 1)) 0)
        let S3 := Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k ≠
            evalWord M_fin.gens (T.words[r].drop (p + 1)) k)
        have hsub : Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop p) k) ⊆ S1 ∪ (S2' ∪ S3) := by
          intro k hk; rcases h_tri k (Finset.mem_filter.mp hk).2 with ha | hb | hc
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Equiv.apply_symm_apply _ _⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
        have hc_le_sum := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have hS2' : S2'.card ≤ S2.card := Finset.card_image_le
        have hcast_nat : (Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop p) k)).card ≤
            S1.card + S2.card + S3.card := by omega
        have hcast : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop p) k)).card : ℝ) ≤
            (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
          have h := Nat.cast_le (α := ℝ).mpr hcast_nat
          push_cast at h; exact h
        push_cast
        rw [show 16 * ((d : ℝ) + 1) * (n_len : ℝ) * ν =
          4 * (n_len : ℝ) * ν + 12 * (n_len : ℝ) * ν + 16 * (d : ℝ) * (n_len : ℝ) * ν by ring]
        linarith
    have h0 := hsuff T.words[r].length le_rfl
    have hset : Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k) =
        Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (suffixNameIdx T r.1 (T.words[r].length - T.words[r].length)) 0).symm k ≠
            evalWord M_fin.gens
              (T.words[r].drop (T.words[r].length - T.words[r].length)) k) := by
      ext k; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, wordNameIdx, Nat.sub_self, List.drop_zero]
    rw [hset]; exact h0
  exact hword_dis

lemma permTest_soundness_step4 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (hn_pos : 0 < n_len) (m4 : ℕ) (e0 : ℝ) (he0_nn : 0 ≤ e0)
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ4 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3) (hπ3_mIdx : π_op3 mIdx = 1)
    (j_i γ_i : Fin n_len → ℕ) (hjγ_lt : ∀ i, j_i i < 9 ^ P.mWords ∧ γ_i i < P.q)
    (hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1)
    (hM4_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m4 : ℝ) * e0) :
    ∃ M_fin : FinitePermModel T,
      1 - (acceptanceFrac T M_fin : ℝ) ≤
        (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
          ((m4 : ℝ) * (P.epsInv : ℝ) * e0) := by
  classical
  let ν : ℝ := (m4 : ℝ) * (P.epsInv : ℝ) * e0
  have hν_nn : 0 ≤ ν := by positivity
  let π_op0 := ptP0 P π_op3
  let D_fail_set := ptDFail T P j_i
  let D_fail : ℝ := (D_fail_set.card : ℝ)
  let FalsePosSet := ptFPSet T P π_op3 j_i
  let MissedFPSet := ptMFPSet T P π_op3 j_i
  have hDZ_C_le : ∀ z0 z1 z2 : Fin n_len → Bool,
      ((ptDFail T P j_i).card : ℝ) + ptZFn T P π_op3 j_i z0 +
        ptCFn T P π_op3 j_i z0 z1 z2 ≤ (n_len : ℝ) * ν :=
    fun z0 z1 z2 => permTest_step4_DZ_C_le T P hm hn hr hq hq32 n_len m4 e0 π_op3 σ4 mIdx
      hmIdx_slot hπ3_mIdx j_i γ_i hjγ_lt hσ4_mIdx hM4_probe z0 z1 z2
  obtain ⟨_, hC_abs, hDfail_le_raw, hFP_le_raw⟩ :=
    permTest_step4_FP_bounds T P π_op3 j_i ν hDZ_C_le
  have hDfail_le : D_fail ≤ (n_len : ℝ) * ν := hDfail_le_raw
  have hFP_le : (FalsePosSet.card : ℝ) ≤ 2 * (n_len : ℝ) * ν := hFP_le_raw
  obtain ⟨_, _, hrow_L1, hrow_nz⟩ := permTest_step4_rowSum_L1 T P π_op3 j_i ν hC_abs
  obtain ⟨hMFP_le_raw, hrel_disagree⟩ :=
    permTest_step4_MFP_and_rel T P π_op3 j_i ν hrow_L1 hrow_nz
  have hMFP_le : (MissedFPSet.card : ℝ) ≤ 2 * (n_len : ℝ) * ν := hMFP_le_raw
  obtain ⟨hmem_opRel, hletter_dis⟩ :=
    permTest_step4_letter_dis T P hn_pos π_op3 ν hν_nn hrel_disagree
  have hword_dis_raw :=
    permTest_step4_word_dis T P hn_pos π_op3 ν hν_nn hmem_opRel hletter_dis
  let M_fin : FinitePermModel T := ⟨n_len, hn_pos, fun s => (π_op0 (1 + s.1) 0).symm⟩
  have hword_dis : ∀ r : Fin T.words.length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) ≤
      16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν := hword_dis_raw
  let BadVerts := Finset.univ.filter (fun k : Fin n_len => vertexPasses T M_fin k = false)
  have hBadVerts_sub : BadVerts ⊆ D_fail_set ∪ FalsePosSet ∪ MissedFPSet ∪
      Finset.univ.biUnion (fun r : Fin T.words.length =>
        Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)) := by
    intro k hk; by_contra hnot
    have h1 : k ∉ D_fail_set := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have h2 : k ∉ FalsePosSet := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have h3 : k ∉ MissedFPSet := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_union_right _ h))
    have h4 : ∀ r : Fin T.words.length,
        (π_op0 (wordNameIdx T r.1) 0).symm k = evalWord M_fin.gens T.words[r] k := fun r => by
      by_contra hne; apply hnot
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
    have hacc_t : T.accept (colorMatchVec P.mWords (j_i k)) = true := by
      by_contra hf; apply h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩
    have hvec_eq : T.words.map (fun w => decide (evalWord M_fin.gens w k = k)) =
        colorMatchVec P.mWords (j_i k) := by
      unfold colorMatchVec; refine List.ext_getElem (by simp [hm]) (fun r hr1 hr2 => ?_)
      simp only [List.getElem_map, List.getElem_range]
      let rf : Fin T.words.length := ⟨r, by simp only [List.length_map] at hr1; exact hr1⟩
      let rm : Fin P.mWords := ⟨r, hm ▸ rf.2⟩
      have h4r := h4 rf
      simp only [Fin.getElem_fin] at h4r; dsimp [rf] at h4r
      rw [← h4r]
      cases hcb : colorMatchBit (j_i k) r
      · rw [decide_eq_false_iff_not]; intro hfix; apply h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rm, hfix, hcb⟩
      · rw [decide_eq_true_eq]; by_contra hne; apply h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rm, hcb, fun heq => hne ?_⟩
        rw [← heq, Equiv.symm_apply_apply]; exact heq.symm
    have hv_t : vertexPasses T M_fin k = true := by unfold vertexPasses; rw [hvec_eq, hacc_t]
    have hv_f := (Finset.mem_filter.mp hk).2
    rw [hv_t] at hv_f; exact Bool.noConfusion hv_f
  have hBad_card : (BadVerts.card : ℝ) ≤
      (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) * (n_len : ℝ) * ν := by
    have hcard_nat : BadVerts.card ≤ D_fail_set.card + FalsePosSet.card + MissedFPSet.card +
        ∑ r : Fin T.words.length, (Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card :=
      (Finset.card_le_card hBadVerts_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
        Finset.card_biUnion_le))
    have hcast : (BadVerts.card : ℝ) ≤ D_fail + (FalsePosSet.card : ℝ) + (MissedFPSet.card : ℝ) +
        ∑ r : Fin T.words.length, ((Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) := by
      have hle : (BadVerts.card : ℝ) ≤
          ((D_fail_set.card + FalsePosSet.card + MissedFPSet.card +
            ∑ r : Fin T.words.length, (Finset.univ.filter (fun k : Fin n_len =>
              (π_op0 (wordNameIdx T r.1) 0).symm k ≠
                evalWord M_fin.gens T.words[r] k)).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_nat
      push_cast at hle; exact hle
    have hsum_w : ∑ r : Fin T.words.length, ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) ≤
        ∑ r : Fin T.words.length, 16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν :=
      Finset.sum_le_sum (fun r _ => hword_dis r)
    by_cases hW0 : T.words.length = 0
    · have hP0 : P.mWords = 0 := hm.trans hW0
      have hFP0 : FalsePosSet.card = 0 := Finset.card_eq_zero.mpr (by
        ext k; simp only [FalsePosSet, ptFPSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; rintro ⟨r, _⟩; exact absurd r.2 (by omega))
      have hMFP0 : MissedFPSet.card = 0 := Finset.card_eq_zero.mpr (by
        ext k; simp only [MissedFPSet, ptMFPSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; rintro ⟨r, _⟩; exact absurd r.2 (by omega))
      rw [hFP0, hMFP0] at hcast; simp only [CharP.cast_eq_zero, add_zero] at hcast
      have hW_emp : ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun r _ => absurd r.2 (by omega))
      have hW_emp2 : ∑ r : Fin T.words.length, ((Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) =
              0 :=
        Finset.sum_eq_zero (fun r _ => absurd r.2 (by omega))
      rw [hW_emp2] at hcast; rw [hW_emp]; linarith [show 0 ≤ (n_len : ℝ) * ν from by positivity]
    · have hW1 : (1 : ℝ) ≤ (T.words.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hW0
      have h14 : 5 * (n_len : ℝ) * ν ≤ (2 + ∑ _r : Fin T.words.length, (14 : ℝ)) * (n_len : ℝ) *
          ν := by
        have h1 : (∑ _r : Fin T.words.length, (14 : ℝ)) = 14 * (T.words.length : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
        rw [h1]; nlinarith [show 0 ≤ (n_len : ℝ) * ν from by positivity]
      calc (BadVerts.card : ℝ)
          ≤ 5 * (n_len : ℝ) * ν +
              ∑ r : Fin T.words.length, 16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν := by
                linarith only [hcast, hDfail_le, hFP_le, hMFP_le, hsum_w]
        _ ≤ (2 + ∑ _r : Fin T.words.length, (14 : ℝ)) * (n_len : ℝ) * ν +
              (∑ r : Fin T.words.length, 16 * (T.words[r].length : ℝ)) * (n_len : ℝ) * ν := by
              simp_rw [← Finset.sum_mul]; linarith only [h14]
        _ = (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
              (n_len : ℝ) * ν := by rw [Finset.sum_add_distrib]; ring
  have hn_posR : (0 : ℝ) < (n_len : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1m : 1 - (acceptanceFrac T M_fin : ℝ) = (BadVerts.card : ℝ) / (n_len : ℝ) := by
    unfold acceptanceFrac; dsimp [M_fin]
    have hpart : (Finset.univ.filter (fun v => vertexPasses T M_fin v = true)).card +
        BadVerts.card = n_len := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin
          n_len)))
        (p := fun v => vertexPasses T M_fin v = true)
      have hbad_eq : Finset.univ.filter (fun v => ¬ (vertexPasses T M_fin v = true)) =
          BadVerts := by
        ext v; simp [BadVerts]
      rw [hbad_eq, Finset.card_univ, Fintype.card_fin] at hc; exact hc
    have hcast : ((Finset.univ.filter (fun v => vertexPasses T M_fin v = true)).card : ℝ) =
        (n_len : ℝ) - (BadVerts.card : ℝ) := by
      have hpartR : ((Finset.univ.filter (fun v => vertexPasses T M_fin v = true)).card : ℝ) +
          (BadVerts.card : ℝ) = (n_len : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) hpart
        push_cast at h; exact h
      linarith only [hpartR]
    push_cast; rw [hcast, one_sub_div hn_posR.ne', sub_sub_cancel]
  have hdiv_le : (BadVerts.card : ℝ) / (n_len : ℝ) ≤
      (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) * ν := by
    rw [div_le_iff₀ hn_posR]; exact le_trans hBad_card (le_of_eq (by ring))
  exact ⟨M_fin, by rw [h1m]; exact hdiv_le⟩

end RigidityStep4

end UMT2
