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
# UMT-2 Chapter 4 Part 4C1: Rigidity Repair, Mask Variance & Step 4
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section RigidityRepairAndStep4

/-! ### Module 6E-1: §5.2-§5.4 Slot Repair, Role Rigidity & Step 4 Finite Model -/

private lemma psiPolyQ_readF_const {nOps : ℕ} {c : ℚ}
    (zRaw : Fin 3 → ℚ) (zSig : Fin (3 * (nOps - 1) + 1) → ℚ)
    (hzR : ∀ k, zRaw k = c)
    (hzS : ∀ ℓ : Fin (3 * (nOps - 1) + 1), ℓ.1 < 3 * (nOps - 1) → zSig ℓ = c)
    {u : ℕ} (hu : u < nOps) (k : Fin 3) :
    (if u = 0 then zRaw k
     else if h : 3 * (u - 1) + k.1 < 3 * (nOps - 1) + 1 then
       zSig ⟨3 * (u - 1) + k.1, h⟩
     else 0) = c := by
  by_cases hu0 : u = 0
  · simp only [hu0, ↓reduceIte]; exact hzR k
  · have hk3 : k.1 < 3 := k.2
    have hlt0 : 3 * (u - 1) + k.1 < 3 * (nOps - 1) := by omega
    have hlt : 3 * (u - 1) + k.1 < 3 * (nOps - 1) + 1 := by omega
    simp only [hu0, ↓reduceIte, hlt, ↓reduceDIte]
    exact hzS ⟨3 * (u - 1) + k.1, hlt⟩ hlt0

private lemma psiPolyQ_const_val (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ))
    (wordIdx : ℕ → ℕ) (accept : List Bool → Bool) (j : ℕ)
    (hrels : ∀ rel ∈ rels, rel.1 < nOps ∧ rel.2.1 < nOps ∧ rel.2.2 < nOps)
    (hwords : ∀ r < mWords, wordIdx r < nOps)
    (c : ℚ) (zRaw : Fin 3 → ℚ) (zSig : Fin (3 * (nOps - 1) + 1) → ℚ)
    (hzR : ∀ k, zRaw k = c)
    (hzS : ∀ ℓ : Fin (3 * (nOps - 1) + 1), ℓ.1 < 3 * (nOps - 1) → zSig ℓ = c) :
    psiPolyQ mWords nOps rels wordIdx accept j zRaw zSig =
      1 - if accept (colorMatchVec mWords j) then (1 : ℚ) else 0 := by
  unfold psiPolyQ; dsimp only
  simp_rw [ite_true]
  have hword : (∑ r : Fin mWords, if colorMatchBit j r.1 then
      ((if wordIdx r.1 = 0 then zRaw 0
        else if h : 3 * (wordIdx r.1 - 1) + (0 : Fin 3).1 < 3 * (nOps - 1) + 1 then
          zSig ⟨3 * (wordIdx r.1 - 1) + (0 : Fin 3).1, h⟩
        else 0) - zRaw 0) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero (fun r _ => by
      by_cases hb : colorMatchBit j r.1 = true
      · simp only [hb, ↓reduceIte]
        rw [psiPolyQ_readF_const zRaw zSig hzR hzS (hwords r.1 r.2) 0, hzR 0, sub_self]
        norm_num
      · have hbf : colorMatchBit j r.1 = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte])
  have hrel0 : (∑ idx : Fin rels.length, ((2 ^ idx.1 : ℕ) : ℚ) *
      ((if rels[idx].1 = 0 then zRaw 0
        else if h : 3 * (rels[idx].1 - 1) + (0 : Fin 3).1 < 3 * (nOps - 1) + 1 then
          zSig ⟨3 * (rels[idx].1 - 1) + (0 : Fin 3).1, h⟩
        else 0) *
       (if rels[idx].2.1 = 0 then zRaw 1
        else if h : 3 * (rels[idx].2.1 - 1) + (1 : Fin 3).1 < 3 * (nOps - 1) + 1 then
          zSig ⟨3 * (rels[idx].2.1 - 1) + (1 : Fin 3).1, h⟩
        else 0) -
       (if rels[idx].2.2 = 0 then zRaw 0
        else if h : 3 * (rels[idx].2.2 - 1) + (0 : Fin 3).1 < 3 * (nOps - 1) + 1 then
          zSig ⟨3 * (rels[idx].2.2 - 1) + (0 : Fin 3).1, h⟩
        else 0) * zRaw 1)) = 0 :=
    Finset.sum_eq_zero (fun idx _ => by
      have hlt := hrels (rels[idx]) (List.getElem_mem idx.2)
      rw [psiPolyQ_readF_const zRaw zSig hzR hzS hlt.1 0,
        psiPolyQ_readF_const zRaw zSig hzR hzS hlt.2.1 1,
        psiPolyQ_readF_const zRaw zSig hzR hzS hlt.2.2 0, hzR 1]
      ring)
  have hdiag0 : (∑ u : Fin nOps, ((2 ^ (rels.length + u.1) : ℕ) : ℚ) *
      ((if u.1 = 0 then zRaw 0
        else if h : 3 * (u.1 - 1) + (0 : Fin 3).1 < 3 * (nOps - 1) + 1 then
          zSig ⟨3 * (u.1 - 1) + (0 : Fin 3).1, h⟩
        else 0) *
       (if u.1 = 0 then zRaw 2
        else if h : 3 * (u.1 - 1) + (2 : Fin 3).1 < 3 * (nOps - 1) + 1 then
          zSig ⟨3 * (u.1 - 1) + (2 : Fin 3).1, h⟩
        else 0) - zRaw 0 * zRaw 2)) = 0 :=
    Finset.sum_eq_zero (fun u _ => by
      rw [psiPolyQ_readF_const zRaw zSig hzR hzS u.2 0,
        psiPolyQ_readF_const zRaw zSig hzR hzS u.2 2, hzR 0, hzR 2]
      ring)
  have hcol0 : (∑ rd : Fin mWords × Fin 3,
      ((2 ^ (rels.length + nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℚ) *
        ((if (colorPairAt j rd.1.1).2 = rd.2 then (1 : ℚ) else 0) *
            (if wordIdx rd.1.1 = 0 then zRaw 0
             else if h : 3 * (wordIdx rd.1.1 - 1) + (0 : Fin 3).1 < 3 * (nOps - 1) + 1 then
               zSig ⟨3 * (wordIdx rd.1.1 - 1) + (0 : Fin 3).1, h⟩
             else 0) *
            ((if wordIdx rd.1.1 = 0 then zRaw 1
              else if h : 3 * (wordIdx rd.1.1 - 1) + (1 : Fin 3).1 < 3 * (nOps - 1) + 1 then
                zSig ⟨3 * (wordIdx rd.1.1 - 1) + (1 : Fin 3).1, h⟩
              else 0) -
             (if wordIdx rd.1.1 = 0 then zRaw 2
              else if h : 3 * (wordIdx rd.1.1 - 1) + (2 : Fin 3).1 < 3 * (nOps - 1) + 1 then
                zSig ⟨3 * (wordIdx rd.1.1 - 1) + (2 : Fin 3).1, h⟩
              else 0)) -
          (if (colorPairAt j rd.1.1).1 = rd.2 then (1 : ℚ) else 0) *
            zRaw 0 * (zRaw 1 - zRaw 2))) = 0 :=
    Finset.sum_eq_zero (fun rd _ => by
      have hw := hwords rd.1.1 rd.1.2
      rw [psiPolyQ_readF_const zRaw zSig hzR hzS hw 0,
        psiPolyQ_readF_const zRaw zSig hzR hzS hw 1,
        psiPolyQ_readF_const zRaw zSig hzR hzS hw 2, hzR 0, hzR 1, hzR 2]
      ring)
  rw [hword, hrel0, hdiag0, hcol0, add_zero, add_zero, add_zero, add_zero]

lemma psiPolyQ_const_nonneg (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ))
    (wordIdx : ℕ → ℕ) (accept : List Bool → Bool) (j : ℕ)
    (hrels : ∀ rel ∈ rels, rel.1 < nOps ∧ rel.2.1 < nOps ∧ rel.2.2 < nOps)
    (hwords : ∀ r < mWords, wordIdx r < nOps)
    (c : ℚ) (zRaw : Fin 3 → ℚ) (zSig : Fin (3 * (nOps - 1) + 1) → ℚ)
    (hzR : ∀ k, zRaw k = c) (hzS : ∀ ℓ, zSig ℓ = c) :
    0 ≤ psiPolyQ mWords nOps rels wordIdx accept j zRaw zSig := by
  rw [psiPolyQ_const_val mWords nOps rels wordIdx accept j hrels hwords c zRaw zSig hzR
    (fun ℓ _ => hzS ℓ)]
  split_ifs <;> norm_num

private lemma psiPolyQ_const_nonneg_lt (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ))
    (wordIdx : ℕ → ℕ) (accept : List Bool → Bool) (j : ℕ)
    (hrels : ∀ rel ∈ rels, rel.1 < nOps ∧ rel.2.1 < nOps ∧ rel.2.2 < nOps)
    (hwords : ∀ r < mWords, wordIdx r < nOps)
    (c : ℚ) (zRaw : Fin 3 → ℚ) (zSig : Fin (3 * (nOps - 1) + 1) → ℚ)
    (hzR : ∀ k, zRaw k = c)
    (hzS : ∀ ℓ : Fin (3 * (nOps - 1) + 1), ℓ.1 < 3 * (nOps - 1) → zSig ℓ = c) :
    0 ≤ psiPolyQ mWords nOps rels wordIdx accept j zRaw zSig := by
  rw [psiPolyQ_const_val mWords nOps rels wordIdx accept j hrels hwords c zRaw zSig hzR hzS]
  split_ifs <;> norm_num

lemma psiPolyQ_const_one_of_accept_false (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ))
    (wordIdx : ℕ → ℕ) (accept : List Bool → Bool) (j : ℕ)
    (hrels : ∀ rel ∈ rels, rel.1 < nOps ∧ rel.2.1 < nOps ∧ rel.2.2 < nOps)
    (hwords : ∀ r < mWords, wordIdx r < nOps)
    (hacc : accept (colorMatchVec mWords j) = false)
    (c : ℚ) (zRaw : Fin 3 → ℚ) (zSig : Fin (3 * (nOps - 1) + 1) → ℚ)
    (hzR : ∀ k, zRaw k = c) (hzS : ∀ ℓ, zSig ℓ = c) :
    psiPolyQ mWords nOps rels wordIdx accept j zRaw zSig = 1 := by
  rw [psiPolyQ_const_val mWords nOps rels wordIdx accept j hrels hwords c zRaw zSig hzR
    (fun ℓ _ => hzS ℓ), hacc]
  norm_num

lemma permTest_binary_power_zero_row (N : ℕ) (c : ℕ → ℤ)
    (hc : ∀ k < N, c k = -1 ∨ c k = 0 ∨ c k = 1)
    (hsum : ∑ k ∈ Finset.range N, ((2 ^ k : ℕ) : ℝ) * (c k : ℝ) = 0) :
    ∀ k < N, c k = 0 := by
  have hsumZ : ∑ k ∈ Finset.range N, (2 : ℤ) ^ k * c k = 0 := by exact_mod_cast hsum
  clear hsum
  induction N with
  | zero => intro k hk; omega
  | succ m ih =>
    have hsplit : ∑ k ∈ Finset.range (m + 1), (2 : ℤ) ^ k * c k =
        (∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k) + (2 : ℤ) ^ m * c m :=
      Finset.sum_range_succ _ m
    rw [hsplit] at hsumZ
    have htail_bnd : |∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k| ≤ (2 : ℤ) ^ m - 1 := by
      have h1 : |∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k| ≤
          ∑ k ∈ Finset.range m, |(2 : ℤ) ^ k * c k| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ k ∈ Finset.range m, |(2 : ℤ) ^ k * c k| ≤
          ∑ k ∈ Finset.range m, (2 : ℤ) ^ k := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hk' := Finset.mem_range.mp hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
        have hck : |c k| ≤ 1 := by
          rcases hc k (by omega) with h | h | h <;> simp [h]
        nlinarith [show (0 : ℤ) ≤ (2 : ℤ) ^ k from pow_nonneg (by norm_num) k]
      have hgeom : ∑ k ∈ Finset.range m, (2 : ℤ) ^ k = (2 : ℤ) ^ m - 1 := by
        clear h1 h2 hsumZ hc ih hsplit
        induction m with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
      linarith
    have hcm0 : c m = 0 := by
      by_contra hne
      have hcm_abs : |c m| = 1 := by
        rcases hc m (by omega) with h | h | h
        · simp [h]
        · exact (hne h).elim
        · simp [h]
      have hpow_eq : |(2 : ℤ) ^ m * c m| = (2 : ℤ) ^ m := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) m), hcm_abs, mul_one]
      have heq_neg : (2 : ℤ) ^ m * c m = - ∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k := by omega
      have habs : |(2 : ℤ) ^ m * c m| = |∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k| := by
        rw [heq_neg, abs_neg]
      linarith
    have hrem : ∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k = 0 := by
      rw [hcm0, mul_zero, add_zero] at hsumZ; exact hsumZ
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih (fun j hj => hc j (by omega)) hrem k hlt
    · exact hcm0

private lemma permTest_repair_plus_symm (P : CompilerParams) {n_len : ℕ} (m : ℕ)
    (curr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4) :
    let L_rem : Fin 4 → Fin n_len → ℕ := fun r j =>
      ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0
    let T_rem : Fin 4 → ℕ := fun r =>
      ∑ ℓ : Fin P.lSig, if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ =
          r then CompilerParams.wSig ℓ.1 else 0
    (∑ r : Fin 4, ∑ j : Fin n_len, (T_rem r - L_rem r j)) =
    ∑ r : Fin 4, ∑ j : Fin n_len, (L_rem r j - T_rem r) := by
  intro L_rem T_rem
  have hL_tot : ∑ r : Fin 4, ∑ j : Fin n_len, L_rem r j =
      ∑ _i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m then CompilerParams.wSig ℓ.1 else 0 := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n_len, ∑ r : Fin 4, L_rem r j =
        ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ (curr i ℓ).1 = j then CompilerParams.wSig ℓ.1 else 0 := by
      intro j; simp only [L_rem]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [Finset.sum_eq_single (curr i ℓ).2]
      · by_cases h1 : ℓ.1 < P.lSig - m <;> by_cases h2 : (curr i ℓ).1 = j <;>
          simp [h1, h2, Prod.ext_iff]
      · intro r _ hne
        have hne' : curr i ℓ ≠ (j, r) := fun h => hne (congrArg Prod.snd h).symm
        simp [hne']
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    simp_rw [h1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.sum_eq_single (curr i ℓ).1]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hT_tot : ∑ r : Fin 4, ∑ _j : Fin n_len, T_rem r =
      ∑ _i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m then CompilerParams.wSig ℓ.1 else 0 := by
    simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1; simp only [T_rem]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.sum_eq_single (sigRawSlot P ℓ)]
    · simp
    · intro r _ hne; simp [hne.symm]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hZ : (∑ r : Fin 4, ∑ j : Fin n_len, ((T_rem r : ℤ) - (L_rem r j : ℤ))) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Nat.cast_sum]
    rw [hT_tot, hL_tot, sub_self]
  have hpt : ∀ r j, (T_rem r : ℤ) - (L_rem r j : ℤ) =
      ((T_rem r - L_rem r j : ℕ) : ℤ) - ((L_rem r j - T_rem r : ℕ) : ℤ) := fun r j => by
    omega
  have hsumZ : (∑ r : Fin 4, ∑ j : Fin n_len, ((T_rem r - L_rem r j : ℕ) : ℤ)) =
      ∑ r : Fin 4, ∑ j : Fin n_len, ((L_rem r j - T_rem r : ℕ) : ℤ) := by
    have h1 : (∑ r : Fin 4, ∑ j : Fin n_len,
        (((T_rem r - L_rem r j : ℕ) : ℤ) - ((L_rem r j - T_rem r : ℕ) : ℤ))) = 0 := by
      simpa [hpt] using hZ
    simp_rw [Finset.sum_sub_distrib] at h1
    omega
  exact_mod_cast hsumZ

private lemma permTest_repair_T_lt_w (P : CompilerParams) (m : ℕ) (hm_le : m + 1 ≤ P.lSig)
    (r : Fin 4) : (∑ ℓ : Fin P.lSig,
      if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
    CompilerParams.wSig (P.lSig - (m + 1)) - 1 := by
  let ℓ0 : Fin P.lSig := ⟨P.lSig - (m + 1), by omega⟩
  let w : ℕ := CompilerParams.wSig ℓ0.1
  have h1 : (∑ ℓ : Fin P.lSig,
      if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
      ∑ ℓ ∈ Finset.range ℓ0.1, 2 ^ ℓ := by
    have hsub : (∑ ℓ : Fin P.lSig,
        if ℓ.1 < ℓ0.1 ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
        ∑ ℓ : Fin P.lSig, if ℓ.1 < ℓ0.1 then 2 ^ ℓ.1 else 0 :=
      Finset.sum_le_sum (fun ℓ _ => by
        unfold CompilerParams.wSig
        by_cases h1 : ℓ.1 < ℓ0.1 <;> by_cases h2 : sigRawSlot P ℓ = r <;> simp [h1, h2])
    have hsplit_fin : (∑ ℓ : Fin P.lSig, if ℓ.1 < ℓ0.1 then 2 ^ ℓ.1 else 0) =
        ∑ k ∈ Finset.range ℓ0.1, 2 ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < ℓ0.1 then 2 ^ k else 0)]
      have hsplit2 := (Finset.sum_range_add (fun k => if k < ℓ0.1 then 2 ^ k else 0)
        ℓ0.1 (P.lSig - ℓ0.1))
      have hadd : ℓ0.1 + (P.lSig - ℓ0.1) = P.lSig := by omega
      rw [hadd] at hsplit2; rw [hsplit2]
      have hzero : ∑ x ∈ Finset.range (P.lSig - ℓ0.1),
          (if ℓ0.1 + x < ℓ0.1 then 2 ^ (ℓ0.1 + x) else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => by simp)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl (fun k hk => by simp [Finset.mem_range.mp hk])
    exact le_trans hsub hsplit_fin.le
  have hgeom : ∑ k ∈ Finset.range ℓ0.1, 2 ^ k = w - 1 := by
    dsimp [w, CompilerParams.wSig]
    clear h1
    induction ℓ0.1 with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have := Nat.one_le_two_pow (n := n)
      omega
  dsimp [ℓ0, w] at hgeom
  exact le_trans h1 hgeom.le

private lemma permTest_repair_bad_card (P : CompilerParams) {n_len : ℕ} (m : ℕ)
    (hm_le : m + 1 ≤ P.lSig) (curr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (pickI : Fin n_len → Fin n_len)
    (hpick_spec : ∀ j ∈ Finset.univ.filter (fun j =>
        ∃ i, curr i ⟨P.lSig - (m + 1), by omega⟩ =
          (j, sigRawSlot P ⟨P.lSig - (m + 1), by omega⟩)),
      curr (pickI j) ⟨P.lSig - (m + 1), by omega⟩ =
        (j, sigRawSlot P ⟨P.lSig - (m + 1), by omega⟩)) :
    let ℓ0 : Fin P.lSig := ⟨P.lSig - (m + 1), by omega⟩
    let r0 : Fin 4 := sigRawSlot P ℓ0
    let goodJ : Finset (Fin n_len) := Finset.univ.filter (fun j => ∃ i, curr i ℓ0 = (j, r0))
    let keptI : Finset (Fin n_len) := goodJ.image pickI
    let badI : Finset (Fin n_len) := Finset.univ \ keptI
    badI.card ≤ ∑ r : Fin 4, ∑ j : Fin n_len,
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0)) := by
  intro ℓ0 r0 goodJ keptI badI
  let w : ℕ := CompilerParams.wSig ℓ0.1
  have hpart : badI.card = ∑ r : Fin 4, ∑ j : Fin n_len,
      (Finset.univ.filter (fun i => i ∈ badI ∧ curr i ℓ0 = (j, r))).card := by
    have h1 : ∀ r : Fin 4, (∑ j : Fin n_len,
        (Finset.univ.filter (fun i => i ∈ badI ∧ curr i ℓ0 = (j, r))).card) =
        (Finset.univ.filter (fun i => i ∈ badI ∧ (curr i ℓ0).2 = r)).card := by
      intro r
      rw [← Finset.card_biUnion (fun j1 _ j2 _ hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro i hi1 hi2
        have e1 := (Finset.mem_filter.mp hi1).2.2
        have e2 := (Finset.mem_filter.mp hi2).2.2
        exact hne (congrArg Prod.fst (e1.symm.trans e2)))]
      congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
        true_and]
      constructor
      · rintro ⟨j, hi, heq⟩; exact ⟨hi, congrArg Prod.snd heq⟩
      · rintro ⟨hi, hr⟩; exact ⟨(curr i ℓ0).1, hi, Prod.ext rfl hr⟩
    simp_rw [h1]
    rw [← Finset.card_biUnion (fun r1 _ r2 _ hne => by
      rw [Function.onFun, Finset.disjoint_left]; intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.2.symm.trans (Finset.mem_filter.mp hi2).2.2))]
    congr 1; ext i; simp
  rw [hpart]
  refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun j _ => ?_))
  let C := Finset.univ.filter (fun i => i ∈ badI ∧ curr i ℓ0 = (j, r))
  change C.card ≤ _
  by_cases hC0 : C.card = 0
  · simp [hC0]
  · have hw1 : 1 ≤ w := by dsimp [w, CompilerParams.wSig]; exact Nat.one_le_two_pow
    by_cases hr0 : r = r0
    · subst hr0
      have hex_kept : pickI j ∈ keptI ∧ curr (pickI j) ℓ0 = (j, r0) := by
        have hex : j ∈ goodJ := by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hC0)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Finset.mem_filter.mp hi).2.2⟩
        exact ⟨Finset.mem_image_of_mem _ hex, hpick_spec j hex⟩
      have hdisj : pickI j ∉ C := fun hm =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).2.1).2 hex_kept.1
      have hL_ge : (C.card + 1) * w ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0 := by
        have hsub : insert (pickI j) C ⊆
            Finset.univ.filter (fun i => curr i ℓ0 = (j, r0)) := by
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | hc
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_kept.2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.2⟩
        have hsum1 : (C.card + 1) * w ≤ ∑ i ∈ Finset.univ.filter (fun i =>
            curr i ℓ0 = (j, r0)), CompilerParams.wSig ℓ0.1 := by
          rw [Finset.sum_const, smul_eq_mul, ← Finset.card_insert_of_notMem hdisj]
          exact Nat.mul_le_mul_right w (Finset.card_le_card hsub)
        have hsum2 : ∑ i ∈ Finset.univ.filter (fun i => curr i ℓ0 = (j, r0)),
            CompilerParams.wSig ℓ0.1 ≤
            ∑ i ∈ Finset.univ.filter (fun i => curr i ℓ0 = (j, r0)), ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hic := (Finset.mem_filter.mp hi).2
          have hℓ_lt : ℓ0.1 < P.lSig - m := by dsimp [ℓ0]; omega
          have h1 := Finset.single_le_sum
            (f := fun ℓ : Fin P.lSig =>
              if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ0)
          have h2 : (if ℓ0.1 < P.lSig - m ∧ curr i ℓ0 = (j, r0) then CompilerParams.wSig ℓ0.1
              else 0) = CompilerParams.wSig ℓ0.1 := by
            simp only [hℓ_lt, hic, and_self, ↓reduceIte]
          rw [h2] at h1
          exact h1
        exact le_trans hsum1 (le_trans hsum2 (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)))
      have hT_le : (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then CompilerParams.wSig ℓ.1 else 0) ≤
          2 * w - 1 := by
        have hsplit : (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then CompilerParams.wSig ℓ.1 else 0) =
            (∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
                CompilerParams.wSig ℓ.1 else 0) + w := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
          have hℓ_eq : (if ℓ0.1 < P.lSig - m ∧ sigRawSlot P ℓ0 = r0 then
              CompilerParams.wSig ℓ0.1 else 0) = w := by
            have hlt : ℓ0.1 < P.lSig - m := by dsimp [ℓ0]; omega
            simp only [hlt, r0, true_and, ↓reduceIte]; rfl
          have hrest : ∑ ℓ ∈ Finset.univ.erase ℓ0,
              (if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then
                CompilerParams.wSig ℓ.1 else 0) =
              ∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
                  CompilerParams.wSig ℓ.1 else 0 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
            have hz : (if ℓ0.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ0 = r0 then
                CompilerParams.wSig ℓ0.1 else 0) = 0 := by simp [ℓ0]
            rw [hz, zero_add]
            refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
            have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h =>
              (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
            have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
            simp [hiff]
          rw [hℓ_eq, hrest, add_comm]
        have hT := permTest_repair_T_lt_w P m hm_le r0
        change _ ≤ w - 1 at hT
        dsimp [w, ℓ0] at hsplit hw1 hT ⊢
        rw [hsplit]
        omega
      have hC1 : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
      have hcw : C.card + w ≤ C.card * w + 1 := by
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hC1
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hw1
        rw [hc, hu]; have : 0 ≤ c * u := Nat.zero_le _; ring_nf; omega
      have hmul_eq : (C.card + 1) * w = C.card * w + w := by rw [Nat.add_mul, one_mul]
      refine Nat.le_sub_of_add_le (by omega)
    · have hL_ge : C.card * w ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0 := by
        have hsum1 : C.card * w = ∑ _i ∈ C, w := by simp
        rw [hsum1]
        refine le_trans (Finset.sum_le_sum (fun i hi => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _))
        have hic := (Finset.mem_filter.mp hi).2.2
        have hlt : ℓ0.1 < P.lSig - m := by dsimp [ℓ0]; omega
        have h1 := Finset.single_le_sum
          (f := fun ℓ : Fin P.lSig =>
            if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ0)
        have h2 : (if ℓ0.1 < P.lSig - m ∧ curr i ℓ0 = (j, r) then CompilerParams.wSig ℓ0.1
            else 0) = w := by
          simp only [hlt, hic, and_self, ↓reduceIte]; rfl
        rw [h2] at h1
        exact h1
      have hT_le : (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
          w - 1 := by
        have hrew : (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) =
            ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
                CompilerParams.wSig ℓ.1 else 0 := by
          refine Finset.sum_congr rfl (fun ℓ _ => ?_)
          by_cases hℓ0' : ℓ = ℓ0
          · subst hℓ0'; have : sigRawSlot P ℓ0 ≠ r := Ne.symm hr0; simp [this]
          · have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h => hℓ0' (Fin.ext h)
            have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
            simp [hiff]
        rw [hrew]; exact permTest_repair_T_lt_w P m hm_le r
      have hC1 : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
      have hcw : C.card + w ≤ C.card * w + 1 := by
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hC1
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hw1
        rw [hc, hu]; have : 0 ≤ c * u := Nat.zero_le _; ring_nf; omega
      refine Nat.le_sub_of_add_le (by omega)

private lemma permTest_repair_next_P (P : CompilerParams) {n_len : ℕ} (P_plus m : ℕ)
    (hm_le : m + 1 ≤ P.lSig) (curr nextCurr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (badI : Finset (Fin n_len))
    (hL_next : ∀ i (ℓ : Fin P.lSig), ℓ.1 < P.lSig - (m + 1) → nextCurr i ℓ = curr i ℓ)
    (hcard_bo : badI.card = (Finset.univ \ Finset.univ.filter (fun j : Fin n_len =>
      ∃ i, curr i ⟨P.lSig - (m + 1), by omega⟩ =
        (j, sigRawSlot P ⟨P.lSig - (m + 1), by omega⟩))).card)
    (hbad_le : badI.card ≤ ∑ r : Fin 4, ∑ j : Fin n_len,
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0)))
    (hcurr_P : (∑ r : Fin 4, ∑ j : Fin n_len,
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0))) ≤
      (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus) :
    (∑ r : Fin 4, ∑ j : Fin n_len,
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
          CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
          CompilerParams.wSig ℓ.1 else 0))) ≤
      (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t)) * P_plus := by
  let ℓ0 : Fin P.lSig := ⟨P.lSig - (m + 1), by omega⟩
  let r0 : Fin 4 := sigRawSlot P ℓ0
  let w : ℕ := CompilerParams.wSig ℓ0.1
  let goodJ : Finset (Fin n_len) := Finset.univ.filter (fun j => ∃ i, curr i ℓ0 = (j, r0))
  let omitJ : Finset (Fin n_len) := Finset.univ \ goodJ
  have hpt_le : ∀ r : Fin 4, ∀ j : Fin n_len,
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
          CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
          CompilerParams.wSig ℓ.1 else 0)) ≤
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0)) +
      if r = r0 ∧ j ∈ omitJ then w else 0 := by
    intro r j
    have hL_eq_curr : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
          CompilerParams.wSig ℓ.1 else 0) =
        ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r) then
            CompilerParams.wSig ℓ.1 else 0 := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => ?_))
      by_cases hℓ : ℓ.1 < P.lSig - (m + 1)
      · simp only [hℓ, hL_next i ℓ hℓ, true_and]
      · simp [hℓ]
    rw [hL_eq_curr]
    by_cases hr0 : r = r0
    · subst hr0
      have hT_sub : (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then CompilerParams.wSig ℓ.1 else 0) =
          (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
              CompilerParams.wSig ℓ.1 else 0) + w := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
        have hℓ_eq : (if ℓ0.1 < P.lSig - m ∧ sigRawSlot P ℓ0 = r0 then
            CompilerParams.wSig ℓ0.1 else 0) = w := by
          have hlt : ℓ0.1 < P.lSig - m := by dsimp [ℓ0]; omega
          simp only [hlt, r0, true_and, ↓reduceIte]; rfl
        have hrest : ∑ ℓ ∈ Finset.univ.erase ℓ0,
            (if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then
              CompilerParams.wSig ℓ.1 else 0) =
            ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
                CompilerParams.wSig ℓ.1 else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
          have hz : (if ℓ0.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ0 = r0 then
              CompilerParams.wSig ℓ0.1 else 0) = 0 := by simp [ℓ0]
          rw [hz, zero_add]
          refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
          have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h =>
            (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
          have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
          simp [hiff]
        rw [hℓ_eq, hrest, add_comm]
      by_cases hj : j ∈ goodJ
      · have hjn : j ∉ omitJ := fun h => (Finset.mem_sdiff.mp h).2 hj
        simp only [hjn, and_false, ↓reduceIte, add_zero]
        obtain ⟨i0, hi0⟩ := (Finset.mem_filter.mp hj).2
        have hL_ge : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0) ≥
            (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
                CompilerParams.wSig ℓ.1 else 0) + w := by
          have hsplit_i : ∀ i : Fin n_len, (∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then
                CompilerParams.wSig ℓ.1 else 0) =
              (∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
                  CompilerParams.wSig ℓ.1 else 0) +
              (if curr i ℓ0 = (j, r0) then w else 0) := fun i => by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
            have h1 : (if ℓ0.1 < P.lSig - m ∧ curr i ℓ0 = (j, r0) then
                CompilerParams.wSig ℓ0.1 else 0) = if curr i ℓ0 = (j, r0) then w else 0 := by
              have hlt : ℓ0.1 < P.lSig - m := by dsimp [ℓ0]; omega
              simp only [hlt, true_and]; rfl
            have h2 : ∑ ℓ ∈ Finset.univ.erase ℓ0,
                (if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then
                  CompilerParams.wSig ℓ.1 else 0) =
                ∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
                    CompilerParams.wSig ℓ.1 else 0 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
              have hz : (if ℓ0.1 < P.lSig - (m + 1) ∧ curr i ℓ0 = (j, r0) then
                  CompilerParams.wSig ℓ0.1 else 0) = 0 := by simp [ℓ0]
              rw [hz, zero_add]
              refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
              have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h =>
                (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
              have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
              simp [hiff]
            rw [h1, h2, add_comm]
          simp_rw [hsplit_i, Finset.sum_add_distrib]
          have hw_i0 : w ≤ ∑ i : Fin n_len, if curr i ℓ0 = (j, r0) then w else 0 := by
            have hle := Finset.single_le_sum
              (f := fun i : Fin n_len => if curr i ℓ0 = (j, r0) then w else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
            simp only [hi0, ↓reduceIte] at hle
            exact hle
          omega
        omega
      · have hjo : j ∈ omitJ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
        simp only [hjo, and_self, ↓reduceIte]
        have hL_le : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
              CompilerParams.wSig ℓ.1 else 0) ≤
            ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then
                CompilerParams.wSig ℓ.1 else 0 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun ℓ _ => by
            by_cases hc : curr i ℓ = (j, r0)
            · by_cases hl : ℓ.1 < P.lSig - (m + 1)
              · have hl2 : ℓ.1 < P.lSig - m := by omega
                simp only [hc, hl, hl2, and_self, ↓reduceIte, le_rfl]
              · simp only [hc, hl, false_and, ↓reduceIte, Nat.zero_le]
            · simp only [hc, and_false, ↓reduceIte, le_rfl]))
        omega
    · have hjo : ¬ (r = r0 ∧ j ∈ omitJ) := fun h => hr0 h.1
      simp only [hjo, ↓reduceIte, add_zero]
      have hT_eq : (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
            CompilerParams.wSig ℓ.1 else 0) =
          ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0 := by
        refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        by_cases hℓ0' : ℓ = ℓ0
        · subst hℓ0'; have : sigRawSlot P ℓ0 ≠ r := Ne.symm hr0; simp [this]
        · have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h => hℓ0' (Fin.ext h)
          have hiff : ℓ.1 < P.lSig - (m + 1) ↔ ℓ.1 < P.lSig - m := by omega
          simp [hiff]
      have hL_le : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r) then
            CompilerParams.wSig ℓ.1 else 0) ≤
          ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun ℓ _ => by
          by_cases hc : curr i ℓ = (j, r)
          · by_cases hl : ℓ.1 < P.lSig - (m + 1)
            · have hl2 : ℓ.1 < P.lSig - m := by omega
              simp only [hc, hl, hl2, and_self, ↓reduceIte, le_rfl]
            · simp only [hc, hl, false_and, ↓reduceIte, Nat.zero_le]
          · simp only [hc, and_false, ↓reduceIte, le_rfl]))
      rw [hT_eq]; omega
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun r _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n_len))) (fun j _ => hpt_le r j))
  simp_rw [Finset.sum_add_distrib] at hsum_pt
  have hw_sum : (∑ r : Fin 4, ∑ j : Fin n_len, if r = r0 ∧ j ∈ omitJ then w else 0) =
      w * omitJ.card := by
    have h1 : ∀ r : Fin 4, (∑ j : Fin n_len, if r = r0 ∧ j ∈ omitJ then w else 0) =
        if r = r0 then w * omitJ.card else 0 := fun r => by
      by_cases hr : r = r0
      · subst hr; simp only [true_and, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_comm, ↓reduceIte]
      · simp [hr]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hIco : Finset.Ico (P.lSig - (m + 1)) P.lSig =
      insert ℓ0.1 (Finset.Ico (P.lSig - m) P.lSig) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; dsimp [ℓ0]; omega
  have hnot : ℓ0.1 ∉ Finset.Ico (P.lSig - m) P.lSig := by
    simp only [Finset.mem_Ico]; dsimp [ℓ0]; omega
  have hprod_eq : ∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t) =
      (1 + w) * ∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t) := by
    rw [hIco, Finset.prod_insert hnot]
  rw [hw_sum, ← hcard_bo] at hsum_pt
  have hbad_cur := le_trans hbad_le hcurr_P
  calc
    (∑ r : Fin 4, ∑ j : Fin n_len,
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
          CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
          CompilerParams.wSig ℓ.1 else 0)))
      ≤ (∑ r : Fin 4, ∑ j : Fin n_len,
          ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
           (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0))) +
          w * badI.card := hsum_pt
    _ ≤ (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus +
          w * ((∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus) :=
          Nat.add_le_add hcurr_P (Nat.mul_le_mul_left w hbad_cur)
    _ = (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig,
          (1 + CompilerParams.wSig t)) * P_plus := by rw [hprod_eq]; ring

private lemma permTest_repair_slots_step (P : CompilerParams) {n_len : ℕ} (hn : 0 < n_len)
    (p_slot : Fin n_len → Fin P.lSig → Fin n_len × Fin 4) (P_plus m : ℕ)
    (hm_le : m + 1 ≤ P.lSig) (curr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (hcurr_inj : ∀ ℓ : Fin P.lSig, P.lSig - m ≤ ℓ.1 →
      (∀ i, (curr i ℓ).2 = sigRawSlot P ℓ) ∧ Function.Injective (fun i => (curr i ℓ).1))
    (hcurr_P : (∑ r : Fin 4, ∑ j : Fin n_len,
      ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
       (∑ ℓ : Fin P.lSig,
        if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0))) ≤
      (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus)
    (hcurr_diff : (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
      curr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)).card ≤
      m * (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus) :
    ∃ nextCurr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4,
      (∀ ℓ : Fin P.lSig, P.lSig - (m + 1) ≤ ℓ.1 →
        (∀ i, (nextCurr i ℓ).2 = sigRawSlot P ℓ) ∧
        Function.Injective (fun i => (nextCurr i ℓ).1)) ∧
      (∑ r : Fin 4, ∑ j : Fin n_len,
        ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
            CompilerParams.wSig ℓ.1 else 0) -
         (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
            CompilerParams.wSig ℓ.1 else 0))) ≤
        (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t)) * P_plus ∧
      (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
        nextCurr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)).card ≤
        (m + 1) * (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig,
          (1 + CompilerParams.wSig t)) * P_plus := by
  let ℓ0 : Fin P.lSig := ⟨P.lSig - (m + 1), by omega⟩
  let r0 : Fin 4 := sigRawSlot P ℓ0
  let goodJ : Finset (Fin n_len) := Finset.univ.filter (fun j => ∃ i, curr i ℓ0 = (j, r0))
  let pickI : Fin n_len → Fin n_len := fun j =>
    if h : ∃ i, curr i ℓ0 = (j, r0) then Classical.choose h else ⟨0, hn⟩
  have hpick_spec : ∀ j ∈ goodJ, curr (pickI j) ℓ0 = (j, r0) := fun j hj => by
    have ex := (Finset.mem_filter.mp hj).2
    dsimp [pickI]; simp only [ex, ↓reduceDIte]
    exact Classical.choose_spec ex
  have hpick_inj : Set.InjOn pickI (goodJ : Set (Fin n_len)) := by
    intro j1 hj1 j2 hj2 heq
    have h1 := hpick_spec j1 hj1; have h2 := hpick_spec j2 hj2
    rw [heq] at h1; exact congrArg Prod.fst (h1.symm.trans h2)
  let keptI : Finset (Fin n_len) := goodJ.image pickI
  have hkept_card : keptI.card = goodJ.card := Finset.card_image_of_injOn hpick_inj
  let badI : Finset (Fin n_len) := Finset.univ \ keptI
  let omitJ : Finset (Fin n_len) := Finset.univ \ goodJ
  have hcard_bo : badI.card = omitJ.card := by
    have hk_sub : keptI ⊆ Finset.univ := Finset.subset_univ _
    have hg_sub : goodJ ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hk_sub, Finset.card_sdiff_of_subset hg_sub, hkept_card]
  have hcard_type : Fintype.card badI = Fintype.card omitJ := by
    simp only [Fintype.card_coe]; exact hcard_bo
  let ePair : badI ≃ omitJ := Fintype.equivOfCardEq hcard_type
  let nextCurr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4 := fun i ℓ =>
    if h : ℓ = ℓ0 ∧ i ∈ badI then ((ePair ⟨i, h.2⟩).1, r0) else curr i ℓ
  have hnext_inj : ∀ ℓ : Fin P.lSig, P.lSig - (m + 1) ≤ ℓ.1 →
      (∀ i, (nextCurr i ℓ).2 = sigRawSlot P ℓ) ∧
      Function.Injective (fun i => (nextCurr i ℓ).1) := by
    intro ℓ hℓ
    by_cases hℓ0 : ℓ = ℓ0
    · subst hℓ0
      constructor
      · intro i; dsimp [nextCurr]; by_cases hi : i ∈ badI
        · simp [hi, r0]
        · simp only [hi, and_false, ↓reduceDIte]
          have hk : i ∈ keptI := by
            by_contra hnk; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          exact congrArg Prod.snd (hpick_spec j hj)
      · intro i1 i2 heq
        dsimp [nextCurr] at heq
        by_cases h1 : i1 ∈ badI <;> by_cases h2 : i2 ∈ badI
        · simp only [h1, h2, true_and, ↓reduceDIte] at heq
          exact congrArg Subtype.val (ePair.injective (Subtype.ext heq))
        · simp only [h1, h2, true_and, and_false, ↓reduceDIte] at heq
          have hk2 : i2 ∈ keptI := by
            by_contra hnk; exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
          obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hk2
          have hc2 := congrArg Prod.fst (hpick_spec j2 hj2)
          rw [← heq] at hc2
          have hmem := (ePair ⟨i1, h1⟩).2
          dsimp only at hc2; rw [← hc2] at hj2; exact False.elim ((Finset.mem_sdiff.mp hmem).2 hj2)
        · simp only [h1, h2, true_and, and_false, ↓reduceDIte] at heq
          have hk1 : i1 ∈ keptI := by
            by_contra hnk; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
          obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hk1
          have hc1 := congrArg Prod.fst (hpick_spec j1 hj1)
          rw [heq] at hc1
          have hmem := (ePair ⟨i2, h2⟩).2
          dsimp only at hc1; rw [← hc1] at hj1; exact False.elim ((Finset.mem_sdiff.mp hmem).2 hj1)
        · simp only [h1, h2, and_false, ↓reduceDIte] at heq
          have hk1 : i1 ∈ keptI := by
            by_contra hnk; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
          have hk2 : i2 ∈ keptI := by
            by_contra hnk; exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
          obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hk1
          obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hk2
          have hc1 := hpick_spec j1 hj1; have hc2 := hpick_spec j2 hj2
          have hj_eq : j1 = j2 := (congrArg Prod.fst hc1).symm.trans
            (heq.trans (congrArg Prod.fst hc2))
          subst hj_eq; rfl
    · have hlt : P.lSig - m ≤ ℓ.1 := by
        have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h => hℓ0 (Fin.ext h)
        omega
      have hne_0 : ∀ i, nextCurr i ℓ = curr i ℓ := fun i => by simp [nextCurr, hℓ0]
      simp_rw [hne_0]; exact hcurr_inj ℓ hlt
  have hbad_le := permTest_repair_bad_card P m hm_le curr pickI hpick_spec
  dsimp only at hbad_le
  have hL_next : ∀ i (ℓ : Fin P.lSig), ℓ.1 < P.lSig - (m + 1) → nextCurr i ℓ = curr i ℓ :=
    fun i ℓ hℓ => by
      have hne : ℓ ≠ ℓ0 := fun h => by subst h; dsimp [ℓ0] at hℓ; omega
      simp [nextCurr, hne]
  have hnext_P := permTest_repair_next_P P P_plus m hm_le curr nextCurr badI hL_next
    hcard_bo hbad_le hcurr_P
  have hnext_diff : (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
      nextCurr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)).card ≤
      (m + 1) * (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig,
        (1 + CompilerParams.wSig t)) * P_plus := by
    let D_old := Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
      curr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)
    let D_new := badI.image (fun i => (i, ℓ0))
    have hsub : Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
        nextCurr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2) ⊆ D_old ∪ D_new := by
      intro iℓ hiℓ
      have hne := (Finset.mem_filter.mp hiℓ).2
      by_cases hchg : nextCurr iℓ.1 iℓ.2 = curr iℓ.1 iℓ.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hchg ▸ hne⟩)
      · have hcond : iℓ.2 = ℓ0 ∧ iℓ.1 ∈ badI := by
          by_contra hnc; apply hchg; simp [nextCurr, hnc]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨iℓ.1, hcond.2, Prod.ext rfl hcond.1.symm⟩)
    have hDnew : D_new.card ≤ badI.card := Finset.card_image_le
    have hIco : Finset.Ico (P.lSig - (m + 1)) P.lSig =
        insert ℓ0.1 (Finset.Ico (P.lSig - m) P.lSig) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; dsimp [ℓ0]; omega
    have hnot : ℓ0.1 ∉ Finset.Ico (P.lSig - m) P.lSig := by
      simp only [Finset.mem_Ico]; dsimp [ℓ0]; omega
    have hprod_le : (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) ≤
        ∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t) := by
      rw [hIco, Finset.prod_insert hnot]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hbad_cur := le_trans hbad_le hcurr_P
    calc
      _ ≤ (D_old ∪ D_new).card := Finset.card_le_card hsub
      _ ≤ D_old.card + D_new.card := Finset.card_union_le _ _
      _ ≤ m * (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus +
          (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus :=
          Nat.add_le_add hcurr_diff (le_trans hDnew hbad_cur)
      _ = (m + 1) * (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig,
            (1 + CompilerParams.wSig t)) * P_plus := by ring
      _ ≤ (m + 1) * (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig,
            (1 + CompilerParams.wSig t)) * P_plus :=
          Nat.mul_le_mul_right P_plus (Nat.mul_le_mul_left (m + 1) hprod_le)
  exact ⟨nextCurr, hnext_inj, hnext_P, hnext_diff⟩

lemma permTest_repair_slots (P : CompilerParams) {n_len : ℕ} (hn : 0 < n_len)
    (p_slot : Fin n_len → Fin P.lSig → Fin n_len × Fin 4) :
    let L_load : Fin 4 → Fin n_len → ℕ := fun r j =>
      ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, if p_slot i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0
    let T_target : Fin 4 → ℕ := fun r =>
      ∑ ℓ : Fin P.lSig, if sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0
    let P_plus : ℕ := ∑ r : Fin 4, ∑ j : Fin n_len, (T_target r - L_load r j)
    ∃ π_op : Fin P.lSig → Equiv.Perm (Fin n_len),
      (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
        p_slot iℓ.1 iℓ.2 ≠ (π_op iℓ.2 iℓ.1, sigRawSlot P iℓ.2))).card ≤
        P.lSig * P.Gprod * P_plus := by
  intro L_load T_target P_plus
  have hstep_ind : ∀ m : ℕ, m ≤ P.lSig →
      ∃ curr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4,
        (∀ ℓ : Fin P.lSig, P.lSig - m ≤ ℓ.1 →
          (∀ i, (curr i ℓ).2 = sigRawSlot P ℓ) ∧ Function.Injective (fun i => (curr i ℓ).1)) ∧
        (∑ r : Fin 4, ∑ j : Fin n_len,
          ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
           (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0))) ≤
          (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus ∧
        (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
          curr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)).card ≤
          m * (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨p_slot, fun ℓ hℓ => by exfalso; exact absurd (Nat.lt_of_le_of_lt hℓ ℓ.2) (by omega),
        ?_, by simp⟩
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul]
      have hs := permTest_repair_plus_symm P 0 p_slot
      have hL_eq : ∀ r j, (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig ∧ p_slot i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) =
              L_load r j := by
        intro r j; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => by
          simp [ℓ.2]))
      have hT_eq : ∀ r, (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) =
              T_target r := by
        intro r; refine Finset.sum_congr rfl (fun ℓ _ => by simp [ℓ.2])
      dsimp only at hs
      simp only [Nat.sub_zero] at hs
      simp_rw [hL_eq, hT_eq] at hs ⊢
      exact hs.symm.le
    | succ m ih =>
      intro hm_le
      obtain ⟨curr, hcurr_inj, hcurr_P, hcurr_diff⟩ := ih (Nat.le_of_succ_le hm_le)
      exact permTest_repair_slots_step P hn p_slot P_plus m hm_le curr hcurr_inj hcurr_P
        hcurr_diff
  obtain ⟨curr, hcurr_inj, _, hcurr_diff⟩ := hstep_ind P.lSig le_rfl
  rw [Nat.sub_self, Nat.Ico_zero_eq_range] at hcurr_diff
  have hG_eq : ∏ t ∈ Finset.range P.lSig, (1 + CompilerParams.wSig t) = P.Gprod := rfl
  rw [hG_eq] at hcurr_diff
  have hperm : ∀ ℓ : Fin P.lSig, ∃ π : Equiv.Perm (Fin n_len),
      ∀ i, curr i ℓ = (π i, sigRawSlot P ℓ) := fun ℓ => by
    have h1 := hcurr_inj ℓ (by omega : P.lSig - P.lSig ≤ ℓ.1)
    have hbij : Function.Bijective (fun i : Fin n_len => (curr i ℓ).1) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h1.2, rfl⟩
    refine ⟨Equiv.ofBijective _ hbij, fun i => Prod.ext rfl (h1.1 i)⟩
  choose π_op hπ_op using hperm
  refine ⟨π_op, le_trans (Finset.card_le_card (fun iℓ hiℓ => ?_)) hcurr_diff⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiℓ ⊢
  rw [← hπ_op iℓ.2 iℓ.1] at hiℓ; exact hiℓ.symm

noncomputable def maskSlotDist (q : ℕ) (b : Bool) (tup : Fin q → Fin q) : ℝ :=
  if b then
    (∑ π : Equiv.Perm (Fin q), if (fun r => π r) = tup then (1 : ℝ) else 0) /
      (Fintype.card (Equiv.Perm (Fin q)) : ℝ)
  else
    (∑ c : Fin q, if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ)

lemma maskSlotDist_props {q : ℕ} (hq : 0 < q) (b : Bool) :
    IsProbDist (maskSlotDist q b) ∧
    (∀ r x : Fin q, (∑ tup : Fin q → Fin q, if tup r = x then maskSlotDist q b tup else 0) =
      1 / (q : ℝ)) ∧
    (∀ tup, maskSlotDist q b tup ≠ 0 →
      if b then isLatinTuple q tup = true else isPureTuple q hq tup = true) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)
  have hprob : IsProbDist (maskSlotDist q b) := by
    refine ⟨fun tup => by unfold maskSlotDist; split_ifs <;> positivity, ?_⟩
    unfold maskSlotDist; split_ifs
    · simp_rw [finset_sum_div]
      have h1 : ∀ π : Equiv.Perm (Fin q), (∑ tup : Fin q → Fin q,
          if (fun r => π r) = tup then (1 : ℝ) else 0) /
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) =
          1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := fun π => by
        rw [Finset.sum_eq_single (fun r => π r)]
        · simp
        · intro tup _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have h2 : (∑ tup : Fin q → Fin q, ∑ π : Equiv.Perm (Fin q),
          (if (fun r => π r) = tup then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ)) =
          ∑ π : Equiv.Perm (Fin q), (∑ tup : Fin q → Fin q,
            if (fun r => π r) = tup then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun π _ => (finset_sum_div _ _ _).symm)
      rw [h2]; simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
        div_self hc_pos.ne']
    · have h2 : (∑ tup : Fin q → Fin q, (∑ c : Fin q,
          if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ)) =
          ∑ c : Fin q, (∑ tup : Fin q → Fin q,
            if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ) := by
        simp_rw [finset_sum_div]; rw [Finset.sum_comm]
      have h1 : ∀ c : Fin q, (∑ tup : Fin q → Fin q,
          if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ) = 1 / (q : ℝ) := fun c => by
        rw [Finset.sum_eq_single (fun _ => c)]
        · simp
        · intro tup _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [h2]; simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div,
        div_self hqR.ne']
  refine ⟨hprob, ?_, ?_⟩
  · intro r x; unfold maskSlotDist; split_ifs
    · have hrew : (∑ tup : Fin q → Fin q, if tup r = x then
          (∑ π : Equiv.Perm (Fin q), if (fun r' => π r') = tup then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0) =
          (∑ π : Equiv.Perm (Fin q), if π r = x then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
        have hpt : ∀ tup : Fin q → Fin q, (if tup r = x then (∑ π : Equiv.Perm (Fin q),
            if (fun r' => π r') = tup then (1 : ℝ) else 0) /
              (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0) =
            ∑ π : Equiv.Perm (Fin q), if (fun r' => π r') = tup ∧ π r = x then
              1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0 := fun tup => by
          rw [finset_sum_div]
          by_cases htx : tup r = x
          · simp only [htx, ↓reduceIte]; refine Finset.sum_congr rfl (fun π _ => ?_)
            by_cases hp : (fun r' => π r') = tup
            · have hpr : π r = x := by rw [← htx]; exact congrFun hp r
              simp [hp, hpr]
            · simp [hp]
          · simp only [htx, ↓reduceIte]; refine (Finset.sum_eq_zero (fun π _ => ?_)).symm
            have hno : ¬ ((fun r' => π r') = tup ∧ π r = x) := fun h => htx (by
              rw [← h.2]; exact (congrFun h.1 r).symm)
            simp [hno]
        rw [Finset.sum_congr rfl (fun tup _ => hpt tup), Finset.sum_comm]
        rw [finset_sum_div]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [Finset.sum_eq_single (fun r' => π r')]
        · by_cases hx : π r = x <;> simp [hx]
        · intro tup _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [hrew]
      have hconst : ∀ y : Fin q, (∑ π : Equiv.Perm (Fin q), if π r = y then (1 : ℝ) else 0) =
          ∑ π : Equiv.Perm (Fin q), if π r = x then (1 : ℝ) else 0 := fun y => by
        let eS : Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin q) :=
          { toFun := fun π => π.trans (Equiv.swap y x)
            invFun := fun π => π.trans (Equiv.swap y x)
            left_inv := fun π => by ext z; simp
            right_inv := fun π => by ext z; simp }
        refine Fintype.sum_equiv eS _ _ (fun π => ?_)
        have h : (π r = y) ↔ (eS π r = x) := by
          change π r = y ↔ (Equiv.swap y x) (π r) = x
          exact ⟨fun h => by rw [h, Equiv.swap_apply_left],
            fun h => (Equiv.swap y x).injective (h.trans (Equiv.swap_apply_left y x).symm)⟩
        simp only [h]
      have hsum1 : (∑ y : Fin q, ∑ π : Equiv.Perm (Fin q), if π r = y then (1 : ℝ) else 0) =
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by rw [Finset.sum_comm]; simp
      rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul] at hsum1
      rw [div_eq_div_iff hc_pos.ne' hqR.ne', one_mul]; exact (mul_comm _ _).trans hsum1
    · have hpt : ∀ tup : Fin q → Fin q, (if tup r = x then
          (∑ c : Fin q, if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ) else 0) =
          if tup = (fun _ => x) then 1 / (q : ℝ) else 0 := fun tup => by
        by_cases ht : tup = (fun _ => x)
        · subst ht
          have hfun : ∀ c : Fin q, ((fun _ : Fin q => c) = fun _ : Fin q => x) ↔ c = x :=
            fun c => ⟨fun h => congrFun h r, fun h => h ▸ rfl⟩
          simp [hfun]
        · simp only [ht, ↓reduceIte]; by_cases hrx : tup r = x
          · simp only [hrx, ↓reduceIte]
            have h0 : ∑ c : Fin q, (if (fun _ => c) = tup then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero (fun c _ => by
                by_cases hct : (fun _ => c) = tup
                · exfalso; apply ht
                  have hcr := congrFun hct r
                  rw [← hcr] at hrx
                  rw [← hct]; funext _; exact hrx
                · simp [hct])
            rw [h0, zero_div]
          · simp [hrx]
      rw [Finset.sum_congr rfl (fun tup _ => hpt tup), Finset.sum_ite_eq']
      simp
  · intro tup hne; unfold maskSlotDist at hne; split_ifs at hne with hb
    · simp only [hb, ↓reduceIte]; unfold isLatinTuple; rw [decide_eq_true_eq]
      by_contra hno
      have h0 : ∑ π : Equiv.Perm (Fin q), (if (fun r => π r) = tup then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun π _ => by
          by_cases h : (fun r => π r) = tup
          · exfalso; apply hno; intro x; exact ⟨π.symm x, by rw [← h]; simp⟩
          · simp [h])
      rw [h0, zero_div] at hne; exact hne rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; unfold isPureTuple; rw [decide_eq_true_eq]
      by_contra hno
      have h0 : ∑ c : Fin q, (if (fun _ => c) = tup then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun c _ => by
          by_cases h : (fun _ => c) = tup
          · exfalso; apply hno; intro r; rw [← h]
          · simp [h])
      rw [h0, zero_div] at hne; exact hne rfl

noncomputable def permTestJMask (P : CompilerParams) {n_len : ℕ}
    (z : Fin n_len → Fin 4 → Bool) (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q) : ℝ :=
  ∏ i : Fin n_len, ∏ s : Fin 4, maskSlotDist P.q (z i s) (fun r => Rq r i s)

lemma permTestJMask_valid (P : CompilerParams) {n_len : ℕ}
    (z : Fin n_len → Fin 4 → Bool) :
    IsValidProbeRawJoint P n_len (permTestJMask P z) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let eSlot : (Fin n_len → Fin 4 → (Fin P.q → Fin P.q)) ≃
      (Fin P.q → Fin n_len → Fin 4 → Fin P.q) :=
    { toFun := fun g r i s => g i s r
      invFun := fun Rq i s r => Rq r i s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hp_is : ∀ i s, IsProbDist (maskSlotDist P.q (z i s)) := fun i s =>
    (maskSlotDist_props hq (z i s)).1
  have hpi : IsProbDist (fun g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q) =>
      ∏ i : Fin n_len, ∏ s : Fin 4, maskSlotDist P.q (z i s) (g i s)) :=
    prod_pi_isProbDist (fun _ => Fin 4 → (Fin P.q → Fin P.q))
      (fun i f => ∏ s : Fin 4, maskSlotDist P.q (z i s) (f s))
      (fun i => prod_pi_isProbDist (fun _ => Fin P.q → Fin P.q)
        (fun s => maskSlotDist P.q (z i s)) (fun s => hp_is i s))
  refine ⟨⟨fun Rq => hpi.1 (eSlot.symm Rq),
      (Fintype.sum_equiv eSlot.symm _ _ (fun _ => rfl)).trans hpi.2⟩, ?_, ?_⟩
  · intro r R
    rw [← Equiv.sum_comp eSlot]
    have hpt : ∀ g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q),
        (if eSlot g r = R then permTestJMask P z (eSlot g) else 0) =
        ∏ i : Fin n_len, ∏ s : Fin 4,
          if g i s r = R i s then maskSlotDist P.q (z i s) (g i s) else 0 := fun g => by
      have hiff : eSlot g r = R ↔ ∀ i : Fin n_len, ∀ s : Fin 4, g i s r = R i s :=
        ⟨fun h i s => congrFun (congrFun h i) s, fun h => funext (fun i => funext (fun s => h i s))⟩
      simp only [hiff]
      by_cases hg : ∀ i s, g i s r = R i s
      · have h_all : (∀ i s, g i s r = R i s) ↔ True := iff_true_intro hg
        simp only [h_all, ↓reduceIte]; unfold permTestJMask
        refine Finset.prod_congr rfl (fun i _ =>
          Finset.prod_congr rfl (fun s _ => by simp only [hg i s, ↓reduceIte]; rfl))
      · simp only [hg, ↓reduceIte]
        have hex : ∃ i0 s0, g i0 s0 r ≠ R i0 s0 := by
          by_contra hno; apply hg; intro i s; by_contra hne; exact hno ⟨i, s, hne⟩
        obtain ⟨i0, s0, hne⟩ := hex
        symm; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        exact Finset.prod_eq_zero (Finset.mem_univ s0) (by simp [hne])
    rw [Finset.sum_congr rfl (fun g _ => hpt g),
      ← Fintype.prod_sum (fun i (f : Fin 4 → Fin P.q → Fin P.q) =>
        ∏ s : Fin 4, if f s r = R i s then maskSlotDist P.q (z i s) (f s) else 0)]
    have hfac_i : ∀ i : Fin n_len, (∑ f : Fin 4 → (Fin P.q → Fin P.q), ∏ s : Fin 4,
        if f s r = R i s then maskSlotDist P.q (z i s) (f s) else 0) =
        (1 / (P.q : ℝ)) ^ 4 := fun i => by
      rw [← Fintype.prod_sum (fun s (tup : Fin P.q → Fin P.q) =>
        if tup r = R i s then maskSlotDist P.q (z i s) tup else 0)]
      have hfac_s : ∀ s : Fin 4, (∑ tup : Fin P.q → Fin P.q,
          if tup r = R i s then maskSlotDist P.q (z i s) tup else 0) = 1 / (P.q : ℝ) :=
        fun s => (maskSlotDist_props hq (z i s)).2.1 r (R i s)
      simp_rw [hfac_s, Finset.prod_const, Finset.card_fin]
    simp_rw [hfac_i, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm 4 n_len,
      one_div_pow, Nat.cast_pow]
  · intro Rq hnz i s
    have hs_nz : maskSlotDist P.q (z i s) (fun r => Rq r i s) ≠ 0 := by
      intro h0; apply hnz; unfold permTestJMask
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact Finset.prod_eq_zero (Finset.mem_univ s) h0
    have hp := (maskSlotDist_props hq (z i s)).2.2 (fun r => Rq r i s) hs_nz
    cases hzs : z i s
    · simp only [hzs, Bool.false_eq_true, ↓reduceIte] at hp; exact Or.inl hp
    · simp only [hzs, ↓reduceIte] at hp; exact Or.inr hp

lemma permTest_sig_step_eval (P : CompilerParams) (ℓ : Fin P.lSig)
    (C_ℓ raw_ℓ : Fin P.q → Fin P.q)
    (_hraw : isPureTuple P.q (lt_of_lt_of_le (by norm_num) P.q_ge_32) raw_ℓ = true ∨
      isLatinTuple P.q raw_ℓ = true) :
    let hq := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let t_sig : ℝ := (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
      (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ
    (isLatinTuple P.q raw_ℓ = true →
      0 ≤ t_sig ∧ (isLatinTuple P.q C_ℓ = true → t_sig = 0) ∧
      (isLatinTuple P.q C_ℓ = false → 1 / (2 * (P.q : ℝ)) ≤ t_sig)) ∧
    (isPureTuple P.q hq raw_ℓ = true → isPureTuple P.q hq C_ℓ = true → t_sig = 0) := by
  intro hq t_sig
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hdp := permTestDeltaL_props P ℓ
  have hVC := V_empQ_pure_latin_and_err hq32 C_ℓ
  have hVR := V_empQ_pure_latin_and_err hq32 raw_ℓ
  have hcard_alt : Fintype.card { a : Fin P.q // a.1 ≠ 0 } = P.q - 1 := by
    rw [Fintype.card_subtype, (show Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0) =
      Finset.univ.erase ⟨0, hq⟩ from by ext a; simp [Fin.ext_iff]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hsome_sum : ∀ (f : Fin P.q → { a : Fin P.q // a.1 ≠ 0 } → ℝ),
      (∑ x : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
        (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) * f x.1 x.2) =
      (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) *
        ∑ r : Fin P.q, ∑ alt : { a : Fin P.q // a.1 ≠ 0 }, f r alt := by
    intro f; rw [Fintype.sum_prod_type]; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
  have hqm1_pos : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P.q - 1)
  have hsum_split : (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
      (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) =
      (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q C_ℓ : ℝ) +
      (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) * ∑ r : Fin P.q,
        ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
          (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := by
    rw [Fintype.sum_option]; dsimp [disjointErrSigDist, applyDisjointErr]
    rw [hsome_sum (fun r alt =>
      (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ))]
  have halt_ne : ∀ (r : Fin P.q) (alt : { a : Fin P.q // a.1 ≠ 0 }), C_ℓ r + alt.1 ≠ C_ℓ r := by
    intro r alt h; apply alt.2
    have hval := congrArg Fin.val h
    rw [Fin.val_add] at hval
    have hlt1 : (C_ℓ r).1 < P.q := (C_ℓ r).2
    have hlt2 : alt.1.1 < P.q := alt.1.2
    rcases lt_or_ge ((C_ℓ r).1 + alt.1.1) P.q with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hltq : (C_ℓ r).1 + alt.1.1 - P.q < P.q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hltq] at hval; omega
  have hlat_C : isLatinTuple P.q C_ℓ = true →
      (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ = -(1 / (P.q : ℝ)) := by
    intro hC
    rw [hsum_split]
    have hV0 : (V_empQ P.q C_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by exact_mod_cast (hVC.2.1 hC).1
    have hVs : ∀ (r : Fin P.q) (alt : { a : Fin P.q // a.1 ≠ 0 }),
        (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) =
        0 := fun r alt => by
      have := ((hVC.2.2.2 r (C_ℓ r + alt.1)).2.2 hC (halt_ne r alt)).1
      exact_mod_cast this
    simp_rw [hVs, Finset.sum_const_zero, mul_zero, add_zero, hV0]
    field_simp [hqR.ne']; ring
  have hlat_nonC : isLatinTuple P.q C_ℓ = false →
      -(1 / (P.q : ℝ)) + 1 / (2 * (P.q : ℝ)) ≤
        (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ := by
    intro hC
    rw [hsum_split]
    have hV0 : 0 ≤ (V_empQ P.q C_ℓ : ℝ) := by exact_mod_cast hVC.2.2.1 hC
    have hVs : ∀ (r : Fin P.q) (alt : { a : Fin P.q // a.1 ≠ 0 }),
        (V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ) ≤
        (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := fun r alt => by
      have h0 := ((hVC.2.2.2 r (C_ℓ r + alt.1)).1).1
      have h1 := Rat.cast_le (K := ℝ).mpr h0
      push_cast at h1; exact h1
    have hsum_ge : (P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) ≤
        ∑ r : Fin P.q, ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
          (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := by
      have h1 : ∀ r, ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) ≤
          ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
            (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := fun r => by
        calc
          _ = ∑ _alt : { a : Fin P.q // a.1 ≠ 0 }, ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) := by
                simp [hcard_alt]; ring
          _ ≤ _ := Finset.sum_le_sum (fun alt _ => hVs r alt)
      calc
        (P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ))
            = ∑ _r : Fin P.q, ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) := by
                simp [mul_assoc]
        _ ≤ _ := Finset.sum_le_sum (fun r _ => h1 r)
    have hmul_ge := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hdp.1.le hqm1_pos.le)
    have hrew1 : (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) *
        ((P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ))) =
        (P.q : ℝ) * permTestDeltaL P ℓ * (V_empQ P.q C_ℓ : ℝ) - permTestDeltaL P ℓ := by
      field_simp [hqm1_pos.ne', hqR.ne']
    rw [hrew1] at hmul_ge
    have hq_d := hdp.2.1
    have hq_d2 : 2 * permTestDeltaL P ℓ ≤ 1 / (2 * (P.q : ℝ)) := by
      have h1 : (P.q : ℝ) * (4 * permTestDeltaL P ℓ) < 1 := by linarith
      rw [le_div_iff₀ (by positivity : 0 < 2 * (P.q : ℝ))]
      linarith
    calc -(1 / (P.q : ℝ)) + 1 / (2 * (P.q : ℝ))
        = -(1 / (2 * (P.q : ℝ))) := by ring
      _ ≤ -(2 * permTestDeltaL P ℓ) := by linarith [hq_d2]
      _ ≤ (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q C_ℓ : ℝ) +
          ((P.q : ℝ) * permTestDeltaL P ℓ * (V_empQ P.q C_ℓ : ℝ) - permTestDeltaL P ℓ) -
          permTestDeltaL P ℓ := by
          rw [show (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q C_ℓ : ℝ) +
              ((P.q : ℝ) * permTestDeltaL P ℓ * (V_empQ P.q C_ℓ : ℝ) - permTestDeltaL P ℓ) -
              permTestDeltaL P ℓ = (V_empQ P.q C_ℓ : ℝ) - 2 * permTestDeltaL P ℓ by ring]
          linarith [hV0]
      _ ≤ (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q C_ℓ : ℝ) +
          (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) * ∑ r : Fin P.q,
            ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
              (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) -
          permTestDeltaL P ℓ := by linarith [hmul_ge]
  constructor
  · intro hR
    have hVR_eq : (V_empQ P.q raw_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
      exact_mod_cast (hVR.2.1 hR).1
    refine ⟨?_, fun hC => ?_, fun hC => ?_⟩
    · by_cases hC : isLatinTuple P.q C_ℓ = true
      · rw [show t_sig = (∑ idx, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
            permTestDeltaL P ℓ - (V_empQ P.q raw_ℓ : ℝ) from by ring, hlat_C hC,
                hVR_eq]; ring_nf; exact le_rfl
      · have hCf : isLatinTuple P.q C_ℓ = false := Bool.eq_false_iff.mpr hC
        have h1 := hlat_nonC hCf
        have hpos : 0 ≤ 1 / (2 * (P.q : ℝ)) := by positivity
        dsimp [t_sig]; rw [hVR_eq, neg_div]; linarith
    · dsimp [t_sig]; rw [show (∑ idx, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
          (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ =
          ((∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
            permTestDeltaL P ℓ) - (V_empQ P.q raw_ℓ : ℝ) from by ring, hlat_C hC, hVR_eq]; ring
    · have h1 := hlat_nonC hC
      dsimp [t_sig]; rw [hVR_eq, neg_div]; linarith
  · intro hR hC
    have hVR0 : (V_empQ P.q raw_ℓ : ℝ) = 0 := by exact_mod_cast (hVR.1 hR).1
    have hVC0 : (V_empQ P.q C_ℓ : ℝ) = 0 := by exact_mod_cast (hVC.1 hC).1
    have hVs : ∀ (r : Fin P.q) (alt : { a : Fin P.q // a.1 ≠ 0 }),
        (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) =
        1 / (P.q : ℝ) := fun r alt => by
      have h0 := ((hVC.2.2.2 r (C_ℓ r + alt.1)).2.1 hC (halt_ne r alt)).1
      have h1 := congrArg (Rat.cast : ℚ → ℝ) h0
      push_cast at h1; exact h1
    dsimp [t_sig]; rw [hsum_split, hVR0, hVC0]
    simp_rw [hVs, Finset.sum_const, Finset.card_univ, hcard_alt, nsmul_eq_mul]
    rw [Fintype.card_fin]
    field_simp [hqR.ne', hqm1_pos.ne']; ring

noncomputable def ptUnitDist : Unit → ℝ := fun _ => 1

lemma ptHUnit : IsProbDist ptUnitDist :=
  ⟨fun _ => zero_le_one, by simp [ptUnitDist]⟩

lemma permTest_swap_same (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (n_len : ℕ)
    {S_t : Type} [Fintype S_t] [Nonempty S_t] (pS : S_t → ℝ) (hpS : IsProbDist pS)
    (C_a C_b : (Fin n_len → Fin 4 → Fin P.q) → S_t → Fin n_len → Fin P.lSig → Fin P.q)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hJ : IsValidProbeRawJoint P n_len J) :
    let M_a : ForcedCenterModel T P n_len := ⟨S_t, pS, hpS, C_a⟩
    let M_b : ForcedCenterModel T P n_len := ⟨S_t, pS, hpS, C_b⟩
    probeEq44LHS T P n_len M_b J ≤ probeEq44LHS T P n_len M_a J +
      2 * (P.B : ℝ) * (P.q : ℝ) * ∑ i : Fin n_len,
        ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : S_t,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * pS s *
            (if (fun ℓ => C_a R s i ℓ) ≠ (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := by
  classical
  intro M_a M_b
  have hdiff_pt : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
      (_hJnz : J Rq ≠ 0) (sq : Fin P.q → S_t) (i : Fin n_len),
      (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C_b (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) ≤
      (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C_a (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) +
      2 * (P.B : ℝ) * ∑ r : Fin P.q,
        (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
          then (1 : ℝ) else 0) := by
    intro Rq _hJnz sq i
    by_cases hsame : ∀ r, (fun ℓ => C_a (Rq r) (sq r) i ℓ) = (fun ℓ => C_b (Rq r) (sq r) i ℓ)
    · have hC : (fun ℓ r => C_b (Rq r) (sq r) i ℓ) = (fun ℓ r => C_a (Rq r) (sq r) i ℓ) := by
        funext ℓ r; exact (congrFun (hsame r) ℓ).symm
      have h0 : ∑ r : Fin P.q, (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠
          (fun ℓ => C_b (Rq r) (sq r) i ℓ) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun r _ => by simp [hsame r])
      rw [hC, h0, mul_zero, add_zero]
    · have hex : ∃ r0, (fun ℓ => C_a (Rq r0) (sq r0) i ℓ) ≠
          (fun ℓ => C_b (Rq r0) (sq r0) i ℓ) := by
        by_contra hno; apply hsame; intro r; by_contra hne; exact hno ⟨r, hne⟩
      obtain ⟨r0, hr0⟩ := hex
      have hge1 : 2 * (P.B : ℝ) ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0) := by
        have h1 : (1 : ℝ) ≤ ∑ r : Fin P.q,
            if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0 := by
          have hle := Finset.single_le_sum
            (f := fun r : Fin P.q =>
              if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
                then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
          have h_eq : (if (fun ℓ => C_a (Rq r0) (sq r0) i ℓ) ≠
              (fun ℓ => C_b (Rq r0) (sq r0) i ℓ) then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true 1 0 (eq_true hr0)
          rw [h_eq] at hle; exact hle
        nlinarith [show (0 : ℝ) ≤ 2 * (P.B : ℝ) from by positivity]
      have hpn_b := (probeNoiseProb_props P (fun r => Rq r i)
        (fun ℓ r => C_b (Rq r) (sq r) i ℓ)).1
      have hsub : (∑ η, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C_b (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) -
          (∑ η, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C_a (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) ≤
          2 * (P.B : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (2 * (P.B : ℝ)) := by
            refine Finset.sum_le_sum (fun η _ => ?_)
            rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (hpn_b.1 η)
            have hpb := probeHeightQ_bounds T P hm hn hr
              (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C_b (Rq r) (sq r) i ℓ) η)
            have hpa := probeHeightQ_bounds T P hm hn hr
              (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C_a (Rq r) (sq r) i ℓ) η)
            have hb2 : (probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C_b (Rq r) (sq r) i ℓ) η) : ℝ) < 2 * (P.B : ℝ) := by
              exact_mod_cast hpb.2
            have ha0 : (0 : ℝ) < (probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C_a (Rq r) (sq r) i ℓ) η) : ℝ) := Rat.cast_pos.mpr hpa.1
            linarith
          _ = 2 * (P.B : ℝ) := by rw [← Finset.sum_mul, hpn_b.2, one_mul]
      linarith
  have hsum_all : probeEq44LHS T P n_len M_b J ≤ probeEq44LHS T P n_len M_a J +
      ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
        ∑ sq : Fin P.q → S_t, (∏ r : Fin P.q, pS (sq r)) *
          ∑ i : Fin n_len, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0) := by
    unfold probeEq44LHS; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun Rq _ => ?_)
    by_cases hJnz : J Rq = 0
    · simp [hJnz]
    · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hJ.1.1 Rq)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun sq _ => ?_)
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg (fun r _ => hpS.1 _))
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => hdiff_pt Rq hJnz sq i)
  have herr_eq : (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
      ∑ sq : Fin P.q → S_t, (∏ r : Fin P.q, pS (sq r)) *
        ∑ i : Fin n_len, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0)) =
      2 * (P.B : ℝ) * (P.q : ℝ) * ∑ i : Fin n_len,
        ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : S_t,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * pS s *
          (if (fun ℓ => C_a R s i ℓ) ≠ (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := by
    have hswap1 : (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
        J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) * ∑ i : Fin n_len,
          2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ i : Fin n_len,
          ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
            J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
              (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
                then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      have h_inner : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q),
          (∑ sq : Fin P.q → S_t, ∑ i : Fin n_len, ∑ r : Fin P.q,
            J Rq * ((∏ r', pS (sq r')) * (2 * (P.B : ℝ) *
              (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
                then (1 : ℝ) else 0)))) =
          ∑ r : Fin P.q, ∑ i : Fin n_len, ∑ sq : Fin P.q → S_t,
            2 * (P.B : ℝ) * (J Rq * ((∏ r', pS (sq r')) *
              (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
                then (1 : ℝ) else 0))) := fun Rq => by
        calc
          _ = ∑ sq : Fin P.q → S_t, ∑ r : Fin P.q, ∑ i : Fin n_len,
                J Rq * ((∏ r', pS (sq r')) * (2 * (P.B : ℝ) *
                  (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
                    then (1 : ℝ) else 0))) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ r : Fin P.q, ∑ sq : Fin P.q → S_t, ∑ i : Fin n_len,
                J Rq * ((∏ r', pS (sq r')) * (2 * (P.B : ℝ) *
                  (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
                    then (1 : ℝ) else 0))) := Finset.sum_comm
          _ = ∑ r : Fin P.q, ∑ i : Fin n_len, ∑ sq : Fin P.q → S_t,
                J Rq * ((∏ r', pS (sq r')) * (2 * (P.B : ℝ) *
                  (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
                    then (1 : ℝ) else 0))) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
              Finset.sum_congr rfl (fun _ _ => by ring)))
      rw [Finset.sum_congr rfl (fun Rq _ => h_inner Rq), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
    have hrole : ∀ r i, (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
        J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0)) =
        ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : S_t,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * pS s *
          (if (fun ℓ => C_a R s i ℓ) ≠ (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := by
      intro r i
      have hm_sq : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q),
          (∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0)) =
          ∑ s : S_t, pS s * (if (fun ℓ => C_a (Rq r) s i ℓ) ≠
            (fun ℓ => C_b (Rq r) s i ℓ) then (1 : ℝ) else 0) := fun Rq => by
        have hpt : ∀ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0) =
            ∑ s : S_t, (if sq r = s then ∏ r', pS (sq r') else 0) *
              (if (fun ℓ => C_a (Rq r) s i ℓ) ≠ (fun ℓ => C_b (Rq r) s i ℓ)
                then (1 : ℝ) else 0) := fun sq => by
          rw [Finset.sum_eq_single (sq r)]
          · simp
          · intro s _ hne; simp [hne.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun sq _ => hpt sq), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← Finset.sum_mul, prod_pi_eval_marginal (fun _ => S_t) (fun _ => pS)
          (fun _ => hpS) r s]
      simp_rw [hm_sq]
      have hpt_Rq : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q), J Rq * ∑ s : S_t, pS s *
          (if (fun ℓ => C_a (Rq r) s i ℓ) ≠ (fun ℓ => C_b (Rq r) s i ℓ)
            then (1 : ℝ) else 0) =
          ∑ R : Fin n_len → Fin 4 → Fin P.q, (if Rq r = R then J Rq else 0) *
            ∑ s : S_t, pS s * (if (fun ℓ => C_a R s i ℓ) ≠
              (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := fun Rq => by
        rw [Finset.sum_eq_single (Rq r)]
        · simp
        · intro R _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl (fun Rq _ => hpt_Rq Rq), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun R _ => ?_)
      rw [← Finset.sum_mul, hJ.2.1 r R, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hswap1]; simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [← herr_eq]; exact hsum_all
-- Pure/Latin invariance of `isNearPrototypeQ` and `F_empQ` under `applyDisjointErr`

lemma permTest_near_PL (P : CompilerParams) (hq : 0 < P.q)
    (C_ℓ : Fin P.q → Fin P.q) (idx : DisjointErrIdx P.q)
    (hPL : isPureTuple P.q hq C_ℓ = true ∨ isLatinTuple P.q C_ℓ = true) :
    isNearPrototypeQ P.q (applyDisjointErr C_ℓ idx) = true ∧
    F_empQ P.q (applyDisjointErr C_ℓ idx) = if isLatinTuple P.q C_ℓ then 1 else 0 := by
  have hq32 := P.q_ge_32
  have hV := V_empQ_pure_latin_and_err hq32 C_ℓ
  cases idx with
  | none =>
    dsimp [applyDisjointErr]
    rcases hPL with hp | hl
    · have h1 := hV.1 hp
      have hnl : isLatinTuple P.q C_ℓ = false := by
        by_contra hlt; have hl'' := hV.2.1 (bool_eq_true_of_ne_false hlt)
        linarith [h1.2.2, hl''.2.2]
      simp [h1.2.1, h1.2.2, hnl]
    · have h2 := hV.2.1 hl; simp [hl, h2.2.1, h2.2.2]
  | some ra =>
    dsimp [applyDisjointErr]
    have hne : C_ℓ ra.1 + ra.2.1 ≠ C_ℓ ra.1 := fun h => ra.2.2 (by
      have hval := congrArg Fin.val h
      rw [Fin.val_add] at hval
      have hlt1 : (C_ℓ ra.1).1 < P.q := (C_ℓ ra.1).2
      have hlt2 : ra.2.1.1 < P.q := ra.2.1.2
      rcases lt_or_ge ((C_ℓ ra.1).1 + ra.2.1.1) P.q with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hltq : (C_ℓ ra.1).1 + ra.2.1.1 - P.q < P.q := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hltq] at hval; omega)
    rcases hPL with hp | hl
    · have h1 := (hV.2.2.2 ra.1 (C_ℓ ra.1 + ra.2.1)).2.1 hp hne
      have hnl : isLatinTuple P.q C_ℓ = false := by
        by_contra hlt; have hl'' := hV.2.1 (bool_eq_true_of_ne_false hlt)
        linarith [(hV.1 hp).2.2, hl''.2.2]
      simp [h1.2.1, h1.2.2, hnl]
    · have h2 := (hV.2.2.2 ra.1 (C_ℓ ra.1 + ra.2.1)).2.2 hl hne
      simp [hl, h2.2.1, h2.2.2]

lemma permTest_read1 (P : CompilerParams)
    (v : Fin 3 → ℚ) (s : Fin (3 * (P.nOps - 1) + 1) → ℚ)
    (u : ℕ) (hu : u < P.nOps) (k : Fin 3) :
    (if u = 0 then v k
      else if h : 3 * (u - 1) + k.1 < 3 * (P.nOps - 1) + 1 then
        s ⟨3 * (u - 1) + k.1, h⟩ else 0) =
    (if h : 1 ≤ u then s ⟨3 * (u - 1) + k.1, by
      have hk3 : k.1 < 3 := k.2
      have : u - 1 ≤ P.nOps - 2 := by omega
      have : k.1 ≤ 2 := by omega
      omega⟩ else v k) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have h1u : 1 ≤ u := by omega
    have hlt : 3 * (u - 1) + k.1 < 3 * (P.nOps - 1) + 1 := by
      have hk3 : k.1 < 3 := k.2; omega
    simp only [hu0, ↓reduceIte, h1u, hlt, ↓reduceDIte]

lemma permTest_det_sig_eval (_T : PermTest) (P : CompilerParams) (hq : 0 < P.q)
    (n_len : ℕ) (p : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q)) (z : Fin n_len → Fin 4 → Bool)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q) (hJnz : permTestJMask P z Rq ≠ 0)
    (i : Fin n_len) (ℓ : Fin P.lSig) :
    let C_ℓ : Fin P.q → Fin P.q := fun r => σ i ℓ (Rq r (p i ℓ).1 (p i ℓ).2)
    let raw_ℓ : Fin P.q → Fin P.q := fun r => Rq r i (sigRawSlot P ℓ)
    (isPureTuple P.q hq C_ℓ = true ∨ isLatinTuple P.q C_ℓ = true) ∧
    isLatinTuple P.q C_ℓ = z (p i ℓ).1 (p i ℓ).2 ∧
    (P.aSig ℓ.1 : ℝ) * ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - (V_empQ P.q raw_ℓ : ℝ) -
        permTestDeltaL P ℓ) =
      64 * (CompilerParams.wSig ℓ.1 : ℝ) *
        ((if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0) -
          (if z (p i ℓ).1 (p i ℓ).2 then (1 : ℝ) else 0)) := by
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  intro C_ℓ raw_ℓ
  have hz_nz : ∀ i' s',
      maskSlotDist P.q (z i' s') (fun r => Rq r i' s') ≠ 0 := fun i' s' h0 => by
    apply hJnz; unfold permTestJMask
    exact Finset.prod_eq_zero (Finset.mem_univ i') (Finset.prod_eq_zero (Finset.mem_univ s') h0)
  have hz_src := (maskSlotDist_props hq (z (p i ℓ).1 (p i ℓ).2)).2.2 _
    (hz_nz (p i ℓ).1 (p i ℓ).2)
  have hz_raw := (maskSlotDist_props hq (z i (sigRawSlot P ℓ))).2.2 _
    (hz_nz i (sigRawSlot P ℓ))
  have hV_raw := V_empQ_pure_latin_and_err hq32 raw_ℓ
  have hC_isLat : isLatinTuple P.q C_ℓ = true ↔
      isLatinTuple P.q (fun r => Rq r (p i ℓ).1 (p i ℓ).2) = true := by
    unfold isLatinTuple; simp only [decide_eq_true_eq]; constructor <;> intro hs x
    · obtain ⟨r, hr⟩ := hs (σ i ℓ x); exact ⟨r, (σ i ℓ).injective hr⟩
    · obtain ⟨r, hr⟩ := hs ((σ i ℓ).symm x); exact ⟨r, by dsimp [C_ℓ]; rw [hr]; simp⟩
  have hC_isPure : isPureTuple P.q hq C_ℓ = true ↔
      isPureTuple P.q hq (fun r => Rq r (p i ℓ).1 (p i ℓ).2) = true := by
    unfold isPureTuple; simp only [decide_eq_true_eq]; constructor <;> intro hp r
    · exact (σ i ℓ).injective (hp r)
    · dsimp [C_ℓ]; rw [hp r]
  have hPL_C : isPureTuple P.q hq C_ℓ = true ∨ isLatinTuple P.q C_ℓ = true := by
    cases hzp : z (p i ℓ).1 (p i ℓ).2
    · simp only [hzp, Bool.false_eq_true, ↓reduceIte] at hz_src
      exact Or.inl (hC_isPure.mpr hz_src)
    · simp only [hzp, ↓reduceIte] at hz_src
      exact Or.inr (hC_isLat.mpr hz_src)
  have hLat_b : isLatinTuple P.q C_ℓ = z (p i ℓ).1 (p i ℓ).2 := by
    cases hzp : z (p i ℓ).1 (p i ℓ).2
    · simp only [hzp, Bool.false_eq_true, ↓reduceIte] at hz_src
      by_contra hnt
      have ht : isLatinTuple P.q C_ℓ = true := by
        cases h : isLatinTuple P.q C_ℓ
        · exact absurd h hnt
        · rfl
      have hp := hC_isPure.mpr hz_src
      have hVC := V_empQ_pure_latin_and_err hq32 C_ℓ
      linarith [(hVC.1 hp).2.2, (hVC.2.1 ht).2.2]
    · simp only [hzp, ↓reduceIte] at hz_src
      exact hC_isLat.mpr hz_src
  refine ⟨hPL_C, hLat_b, ?_⟩
  have ha_eq : (P.aSig ℓ.1 : ℝ) = 64 * (P.q : ℝ) * (CompilerParams.wSig ℓ.1 : ℝ) := by
    unfold CompilerParams.aSig; push_cast; ring
  have hev_raw : isPureTuple P.q hq raw_ℓ = true ∨ isLatinTuple P.q raw_ℓ = true := by
    cases hzr : z i (sigRawSlot P ℓ)
    · simp only [hzr, Bool.false_eq_true, ↓reduceIte] at hz_raw; exact Or.inl hz_raw
    · simp only [hzr, ↓reduceIte] at hz_raw; exact Or.inr hz_raw
  have hev := permTest_sig_step_eval P ℓ C_ℓ raw_ℓ hev_raw
  cases hzp : z (p i ℓ).1 (p i ℓ).2
  · simp only [hzp, Bool.false_eq_true, ↓reduceIte] at hz_src
    cases hzr : z i (sigRawSlot P ℓ)
    · simp only [hzr, Bool.false_eq_true, ↓reduceIte] at hz_raw
      have hC_p := hC_isPure.mpr hz_src
      rw [hev.2 hz_raw hC_p, mul_zero]; ring
    · simp only [hzr, ↓reduceIte] at hz_raw
      have hC_p := hC_isPure.mpr hz_src
      have hsum_0 : (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ = 0 := by
        have hpr_self := permTest_sig_step_eval P ℓ C_ℓ C_ℓ (Or.inl hC_p)
        have hVC0 : (V_empQ P.q C_ℓ : ℝ) = 0 := by
          exact_mod_cast ((V_empQ_pure_latin_and_err hq32 C_ℓ).1 hC_p).1
        have h0' := hpr_self.2 hC_p hC_p
        linarith
      have hVR_lat : (V_empQ P.q raw_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
        exact_mod_cast (hV_raw.2.1 hz_raw).1
      rw [show (∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
          (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ =
          ((∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
            permTestDeltaL P ℓ) - (V_empQ P.q raw_ℓ : ℝ) from by ring, hsum_0, hVR_lat, ha_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hqR.ne']; ring
  · simp only [hzp, ↓reduceIte] at hz_src
    cases hzr : z i (sigRawSlot P ℓ)
    · simp only [hzr, Bool.false_eq_true, ↓reduceIte] at hz_raw
      have hC_l := hC_isLat.mpr hz_src
      have hsum_lat : (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ = -(1 /
              (P.q : ℝ)) := by
        have hpr_self := (permTest_sig_step_eval P ℓ C_ℓ C_ℓ (Or.inr hC_l)).1 hC_l
        have hVCl : (V_empQ P.q C_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
          exact_mod_cast ((V_empQ_pure_latin_and_err hq32 C_ℓ).2.1 hC_l).1
        have h0 := hpr_self.2.1 hC_l
        rw [hVCl, neg_div] at h0
        linarith
      have hVR0 : (V_empQ P.q raw_ℓ : ℝ) = 0 := by exact_mod_cast (hV_raw.1 hz_raw).1
      rw [show (∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
          (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ =
          ((∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
            permTestDeltaL P ℓ) - (V_empQ P.q raw_ℓ : ℝ) from by ring, hsum_lat, hVR0, ha_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hqR.ne']; ring
    · simp only [hzr, ↓reduceIte] at hz_raw
      have hC_l := hC_isLat.mpr hz_src
      rw [(hev.1 hz_raw).2.1 hC_l, mul_zero]; ring

lemma permTest_aff_inj (P : CompilerParams) (hq : 0 < P.q) (j γ : ℕ) :
    Function.Injective
      (fun t : Fin P.q => (⟨affineMarker P.q j γ t.1, Nat.mod_lt _ hq⟩ : Fin P.q)) := by
  intro t1 t2 heq
  have hmod : affineMarker P.q j γ t1.1 = affineMarker P.q j γ t2.1 := congrArg Fin.val heq
  unfold affineMarker at hmod
  have hmeq : ((2 * j + 1 : ℤ) * (t1.1 : ℤ) + γ) ≡
      ((2 * j + 1 : ℤ) * (t2.1 : ℤ) + γ) [ZMOD (P.q : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast hmod
  have hdvd : (P.q : ℤ) ∣ ((2 * j + 1 : ℤ) * ((t1.1 : ℤ) - (t2.1 : ℤ))) := by
    have h1 : (P.q : ℤ) ∣ ((2 * j + 1 : ℤ) * (t1.1 : ℤ) + γ) -
        ((2 * j + 1 : ℤ) * (t2.1 : ℤ) + γ) := hmeq.symm.dvd
    rwa [show ((2 * j + 1 : ℤ) * (t1.1 : ℤ) + γ) - ((2 * j + 1 : ℤ) * (t2.1 : ℤ) + γ) =
      (2 * j + 1 : ℤ) * ((t1.1 : ℤ) - (t2.1 : ℤ)) by ring] at h1
  have hcop : Nat.Coprime (2 * j + 1) P.q := by
    unfold CompilerParams.q
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (by exact ⟨j, by omega⟩))
  have hdvd_nat : P.q ∣ (2 * j + 1) * Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) := by
    have h1 := Int.ofNat_dvd_left.mp hdvd
    rw [Int.natAbs_mul, show Int.natAbs (2 * (j : ℤ) + 1) = 2 * j + 1 from by omega] at h1
    exact h1
  have hdvd_t := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
  have hlt : Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) < P.q := by omega
  have h0 : Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_t hlt
  ext; omega

lemma permTest_M2_signal0 (T : PermTest) (P : CompilerParams) (hq : 0 < P.q)
    (n_len : ℕ) (p_fn : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ_fn : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (π_fn : Fin P.lSig → Equiv.Perm (Fin n_len))
    (hp_eq : ∀ i ℓ, p_fn i ℓ = (π_fn ℓ i, sigRawSlot P ℓ))
    (z : Fin n_len → Fin 4 → Bool) (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P z Rq ≠ 0) :
    (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr (fun r => σ_fn i ℓ (Rq r (p_fn i ℓ).1 (p_fn i ℓ).2))
          idx) : ℝ)) -
       (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) = 0 := by
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  have hpt : ∀ (i : Fin n_len) (ℓ : Fin P.lSig), (P.aSig ℓ.1 : ℝ) *
      ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr (fun r => σ_fn i ℓ (Rq r (p_fn i ℓ).1 (p_fn i ℓ).2))
          idx) : ℝ)) -
       (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) =
      64 * (CompilerParams.wSig ℓ.1 : ℝ) *
        ((if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0) -
          (if z (π_fn ℓ i) (sigRawSlot P ℓ) then (1 : ℝ) else 0)) := fun i ℓ => by
    have h1 := (hdet_sig_eval p_fn σ_fn z Rq hJnz i ℓ).2.2
    have hp1 : (p_fn i ℓ).1 = π_fn ℓ i := congrArg Prod.fst (hp_eq i ℓ)
    have hp2 : (p_fn i ℓ).2 = sigRawSlot P ℓ := congrArg Prod.snd (hp_eq i ℓ)
    rw [h1, hp1, hp2]
  simp_rw [hpt, mul_sub]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun ℓ _ => ?_)
  rw [Finset.sum_sub_distrib]
  have hbi := (Equiv.sum_comp (π_fn ℓ) (fun i =>
    64 * (CompilerParams.wSig ℓ.1 : ℝ) *
      (if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0))).symm
  rw [hbi, sub_self]

private lemma permTest_aff_nine_lt (m k : ℕ) (hk : 5 ≤ k) (hle : 2 * 9 ^ m ≤ 2 ^ k) :
    9 ^ m < 2 ^ k / 2 := by
  have heven : ∃ q2, 2 ^ k = 2 * q2 := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨2 ^ (k' + 4), ?_⟩
    rw [hk', show k' + 5 = (k' + 4) + 1 by omega, pow_succ, mul_comm]
  have hne : 2 * 9 ^ m ≠ 2 ^ k := by
    intro heq
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      rw [pow_zero, mul_one] at heq; omega
    · have h3_lhs : 3 ∣ 2 * 9 ^ m :=
        dvd_mul_of_dvd_right (dvd_pow (by decide : 3 ∣ 9) hm_pos.ne') 2
      rw [heq] at h3_lhs
      have hcop : Nat.Coprime 3 (2 ^ k) := Nat.Coprime.pow_right _ (by decide)
      have h1 : 3 ∣ 1 := by
        rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl 3) h3_lhs
      omega
  rcases heven with ⟨q2, hq2⟩
  rw [hq2] at hle hne
  rw [hq2, Nat.mul_div_right _ (by omega)]
  omega

lemma permTest_aff_unique (P : CompilerParams) (hq : 0 < P.q)
    (j1 j2 γ1 γ2 : ℕ) (hj1 : j1 < 9 ^ P.mWords) (hj2 : j2 < 9 ^ P.mWords) (hne : j1 ≠ j2) :
    (Finset.univ.filter (fun t : Fin P.q =>
      affineMarker P.q j1 γ1 t.1 = affineMarker P.q j2 γ2 t.1)).card ≤ P.q / 2 := by
  have heven : 2 ∣ P.q := by
    unfold CompilerParams.q
    obtain ⟨k, hk⟩ : ∃ k, P.kPow = k + 1 := ⟨P.kPow - 1, by have := P.five_le_kPow; omega⟩
    rw [hk, pow_succ]; exact dvd_mul_left 2 _
  have h9_lt : 9 ^ P.mWords < P.q / 2 :=
    permTest_aff_nine_lt P.mWords P.kPow P.five_le_kPow P.q_ge_two_nine
  exact two_mul_sub_eq_mod_count_le P.q j1 j2 γ1 γ2 hq heven hne
    (lt_trans hj1 h9_lt) (lt_trans hj2 h9_lt)
private lemma permTest_step3_pure_marker_find_none (P : CompilerParams)
    (hq : 0 < P.q) (hq32 : 32 ≤ P.q) (n_len : ℕ)
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3)
    (zt : Fin n_len → Bool) (i : Fin n_len) (hzt_it : zt i = true)
    (hzt_m : zt (π_op mIdx i) = false)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P (fun i s => if s = 3 then zt i else false) Rq ≠ 0)
    (η : ProbeNoiseSpace P) :
    findAffineDatum P.q P.mWords (probeObservedMarker P (probeNoiseTuple P (fun r => Rq r i)
      (fun ℓ r => σ1 i ℓ (Rq r (π_op ℓ i) (sigRawSlot P ℓ))) η)) = none := by
  classical
  have haff_inj := permTest_aff_inj P hq
  let z : Fin n_len → Fin 4 → Bool := fun i s => if s = 3 then zt i else false
  let C2 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))
  set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η
  have hmIdx_val : (⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩ : Fin P.lSig) = mIdx := by
    have hlt_or : mIdx.1 < P.lSig - 1 ∨ mIdx.1 = P.lSig - 1 := by
      have := mIdx.2; omega
    rcases hlt_or with hlt | heq
    · exfalso
      have hs := hmIdx_slot
      unfold sigRawSlot at hs
      simp only [hlt, ↓reduceDIte, Fin.ext_iff] at hs
      omega
    · exact Fin.ext heq.symm
  have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
    intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
  unfold findAffineDatum
  rw [List.find?_eq_none]; intro j _hj
  by_contra hnot
  have hγ : ∃ γ ∈ List.range P.q,
      P.q - 1 ≤ ((List.range P.q).filter (fun t =>
        affineMarker P.q j γ t = probeObservedMarker P xs t)).length := by
    have hany : (List.range P.q).any (fun γ => decide (P.q - 1 ≤ ((List.range P.q).filter
        (fun t => affineMarker P.q j γ t = probeObservedMarker P xs t)).length)) = true := by
      cases h : (List.range P.q).any (fun γ => decide (P.q - 1 ≤ ((List.range P.q).filter
          (fun t => affineMarker P.q j γ t = probeObservedMarker P xs t)).length))
      · rw [h] at hnot; simp at hnot
      · rfl
    simpa [List.any_eq_true, decide_eq_true_eq] using hany
  rcases hγ with ⟨γ, _, hγ⟩
  -- Constant value `c0` across all `r` (up to `1` error from `η.1 mIdx`)
  have h3 := (maskSlotDist_props hq (z i 3)).2.2 _ (by
    intro h0; apply hJnz; unfold permTestJMask
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ 3) h0))
  have hzt3 : z i 3 = true := by simp [z, hzt_it]
  rw [hzt3] at h3
  simp only [↓reduceIte] at h3
  have h3_surj : Function.Surjective (fun r => Rq r i 3) := by
    unfold isLatinTuple at h3; rw [decide_eq_true_eq] at h3; exact h3
  have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h3_surj, rfl⟩
  have hmp : z (π_op mIdx i) (sigRawSlot P mIdx) = false := by
    rw [hmIdx_slot]; simp [z, hzt_m]
  have hmp_p := (maskSlotDist_props hq (z (π_op mIdx i) (sigRawSlot P mIdx))).2.2
    _ (by intro h0; apply hJnz; unfold permTestJMask
          exact Finset.prod_eq_zero (Finset.mem_univ _)
            (Finset.prod_eq_zero (Finset.mem_univ _) h0))
  rw [hmp] at hmp_p
  simp only [Bool.false_eq_true, ↓reduceIte] at hmp_p
  unfold isPureTuple at hmp_p; rw [decide_eq_true_eq] at hmp_p
  dsimp only at hmp_p
  have hc_const : ∀ r : Fin P.q, C2 (Rq r) Unit.unit i mIdx =
      C2 (Rq ⟨0, hq⟩) Unit.unit i mIdx := fun r => by
    dsimp [C2]; rw [hmp_p r]
  let r_c : Fin P.q := match η.1 mIdx with | none => ⟨0, hq⟩ | some (r, _) => r
  let t_err : Fin P.q := Rq r_c i 3
  let c0 : ℕ := (C2 (Rq ⟨0, hq⟩) Unit.unit i mIdx).1
  have hobs_c0 : ∀ t : Fin P.q, t ≠ t_err → probeObservedMarker P xs t.1 =
      c0 := by
    intro t ht
    obtain ⟨r, hr⟩ := h3_bij.2 t
    dsimp only at hr
    have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
    have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
      intro r'; have := congrFun (hraw_eq 3) r'
      rw [this]; constructor <;> intro h
      · exact h3_bij.1 ((Fin.ext h).trans hr.symm)
      · subst h; rw [hr]
    have hfind : (List.finRange P.q).find?
        (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
      rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
        (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1),
        ?_, fun r' hr' => ?_⟩
      · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
        have hsplit := List.take_append_drop r.1 (List.finRange P.q)
        rw [List.drop_eq_getElem_cons (by simp : r.1 < (List.finRange P.q).length),
          hget] at hsplit
        exact hsplit.symm
      · have hlt : r'.1 < r.1 := by
          rcases List.mem_take_iff_getElem.mp hr' with ⟨k, hkr_lt, hkr⟩
          simp only [List.getElem_finRange] at hkr
          have hval : k = r'.1 := congrArg Fin.val hkr
          have hk_lt : k < r.1 := lt_of_lt_of_le hkr_lt (Nat.min_le_left _ _)
          omega
        have hne' : r' ≠ r := fun h => Nat.lt_irrefl r'.1 (h ▸ hlt)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, huniq r']; exact hne'
    unfold probeObservedMarker; rw [hfind]; dsimp only; rw [hmIdx_val]
    have hsig_r : mainSig P (xs r).1 mIdx =
        applyDisjointErr (fun r' => C2 (Rq r') Unit.unit i mIdx) (η.1 mIdx) r :=
      mainSig_mainIdxEncode P _ _ _ mIdx
    rw [hsig_r]
    cases hηm : η.1 mIdx with
    | none => dsimp [applyDisjointErr]; exact congrArg Fin.val (hc_const r)
    | some ra =>
      have hne_ra : r ≠ ra.1 := by
        intro h; apply hrc; rw [h]; dsimp [r_c]; rw [hηm]
      dsimp [applyDisjointErr]; simp only [hne_ra, ↓reduceIte]
      exact congrArg Fin.val (hc_const r)
  let S := Finset.univ.filter (fun t : Fin P.q =>
    affineMarker P.q j γ t.1 = probeObservedMarker P xs t.1)
  have hS_le : S.card ≤ 2 := by
    have h1 : (S.erase t_err).card ≤
        1 := Finset.card_le_one.mpr (fun t1 ht1 t2 ht2 => by
      have h1m := Finset.mem_erase.mp ht1; have h2m := Finset.mem_erase.mp ht2
      have ha1 := (Finset.mem_filter.mp h1m.2).2
      have ha2 := (Finset.mem_filter.mp h2m.2).2
      rw [hobs_c0 t1 h1m.1] at ha1; rw [hobs_c0 t2 h2m.1] at ha2
      exact haff_inj j γ (Fin.ext (ha1.trans ha2.symm)))
    have hsub : S ⊆ insert t_err (S.erase t_err) := fun t ht => by
      by_cases hte : t = t_err
      · subst hte; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hte, ht⟩)
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _
        _) (by omega))
  have hlen_eq : ((List.range P.q).filter (fun t =>
      affineMarker P.q j γ t = probeObservedMarker P xs t)).length ≤ S.card := by
    have hmem : ∀ t ∈ (List.range P.q).filter (fun t =>
        affineMarker P.q j γ t = probeObservedMarker P xs t),
        ∃ h : t < P.q, (⟨t, h⟩ : Fin P.q) ∈ S := fun t ht => by
      have hm := List.mem_filter.mp ht
      exact ⟨List.mem_range.mp hm.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        of_decide_eq_true hm.2⟩⟩
    have hnd : ((List.range P.q).filter (fun t =>
        affineMarker P.q j γ t = probeObservedMarker P xs t)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub2 : ((List.range P.q).filter (fun t =>
        affineMarker P.q j γ t = probeObservedMarker P xs t)).toFinset ⊆
        S.image Fin.val := fun t ht => by
      have hm := List.mem_toFinset.mp ht
      obtain ⟨hlt, hms⟩ := hmem t hm
      exact Finset.mem_image.mpr ⟨⟨t, hlt⟩, hms, rfl⟩
    exact le_trans (Finset.card_le_card hsub2) Finset.card_image_le
  omega

private lemma permTest_jmask_slot_prop {P : CompilerParams} (hq : 0 < P.q) {n_len : ℕ}
    (z : Fin n_len → Fin 4 → Bool) (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P z Rq ≠ 0) (i : Fin n_len) (s : Fin 4) :
    if z i s then isLatinTuple P.q (fun r => Rq r i s) = true
    else isPureTuple P.q hq (fun r => Rq r i s) = true := by
  refine (maskSlotDist_props hq (z i s)).2.2 (fun r => Rq r i s) (fun h0 => ?_)
  apply hJnz; unfold permTestJMask
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ s) h0)

private lemma permTest_step3_psi_pt (T : PermTest) (P : CompilerParams)
    (hn : P.nOps = totalOps T) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3)
    (zt : Fin n_len → Bool)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (hJnz : permTestJMask P (fun i s => if s = 3 then zt i else false) Rq ≠ 0)
    (i : Fin n_len) (η : ProbeNoiseSpace P) :
    (if π_op mIdx i ≠ i ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) ≤
      (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
        (fun ℓ r => σ1 i ℓ (Rq r (π_op ℓ i) (sigRawSlot P ℓ))) η) : ℝ) := by
  classical
  have hnear_PL := permTest_near_PL P hq
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  let z : Fin n_len → Fin 4 → Bool := fun i s => if s = 3 then zt i else false
  let C_i : Fin P.lSig → Fin P.q → Fin P.q :=
    fun ℓ r => σ1 i ℓ (Rq r (π_op ℓ i) (sigRawSlot P ℓ))
  set xs := probeNoiseTuple P (fun r => Rq r i) C_i η
  have hmIdx_val : (⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩ : Fin P.lSig) = mIdx := by
    have hlt_or : mIdx.1 < P.lSig - 1 ∨ mIdx.1 = P.lSig - 1 := by
      have := mIdx.2; omega
    rcases hlt_or with hlt | heq
    · exfalso
      have hs := hmIdx_slot
      unfold sigRawSlot at hs
      simp only [hlt, ↓reduceDIte] at hs
      have hv := congrArg Fin.val hs; dsimp at hv; omega
    · exact Fin.ext heq.symm
  have hnear : ∀ ℓ : Fin P.lSig,
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
      F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) =
        if z (π_op ℓ i) (sigRawSlot P ℓ) then 1 else 0 := fun ℓ => by
    have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
        applyDisjointErr (C_i ℓ) (η.1 ℓ) := by
      funext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
    have hdet := hdet_sig_eval (fun i ℓ => (π_op ℓ i, sigRawSlot P ℓ)) σ1 z Rq hJnz i ℓ
    rw [hsig_eq]
    have hpl := hnear_PL _ (η.1 ℓ) hdet.1
    rw [hdet.2.1] at hpl; exact hpl
  have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
      isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
    rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
  have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
    intro s; funext r; exact mainRaw_mainIdxEncode P _ _ _ s
  have hz_raw012 : ∀ k : Fin 3,
      F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩) = 0 := fun k => by
    rw [hraw_eq]
    have hk := permTest_jmask_slot_prop hq z Rq hJnz i ⟨k.1, by omega⟩
    have hs_ne : (⟨k.1, by omega⟩ : Fin 4) ≠ 3 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hzf : z i ⟨k.1, by omega⟩ = false := by simp [z, hs_ne]
    rw [hzf] at hk
    exact ((V_empQ_pure_latin_and_err hq32 _).1 hk).2.2
  have hz_sig_lt : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1), ℓ.1 < P.lSig - 1 →
      F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
          by unfold CompilerParams.lSig; exact ℓ.2⟩) = 0 := fun ℓ hlt => by
    rw [(hnear _).2]
    have hs_lt3 : sigRawSlot P ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩ ≠ 3 := by
      unfold sigRawSlot; simp only [hlt, ↓reduceDIte]
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [z, hs_lt3]
  have hmIdx_F : F_empQ P.q (fun r => mainSig P (xs r).1 mIdx) =
      if zt (π_op mIdx i) then 1 else 0 := by
    rw [(hnear mIdx).2, hmIdx_slot]; dsimp [z]
  unfold probePsiQ
  simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hzt_i : zt i = false
  · have hpure3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = true := by
      rw [hraw_eq 3]
      have h3 := permTest_jmask_slot_prop hq z Rq hJnz i 3
      have hzf : z i 3 = false := by simp [z, hzt_i]
      rw [hzf] at h3; exact h3
    simp only [hpure3, ↓reduceIte]
    by_cases hzt_m : zt (π_op mIdx i) = true
    · rw [hmIdx_val, hmIdx_F]
      by_cases hi_mov : π_op mIdx i ≠ i <;> simp [hzt_m, hzt_i, hi_mov]
    · have hmf : zt (π_op mIdx i) = false := Bool.eq_false_iff.mpr hzt_m
      have hzero_F : F_empQ P.q (fun r => mainSig P (xs r).1 mIdx) = 0 := by
        rw [hmIdx_F, hmf]; simp
      have hne1 : (0 : ℚ) ≠ 1 := by norm_num
      rw [hmIdx_val, hzero_F]; simp only [hne1, ↓reduceIte]
      have hneq_b : ¬ (π_op mIdx i ≠ i ∧ zt (π_op mIdx i) ≠ zt i) := fun h =>
        h.2 (hmf.trans hzt_i.symm)
      simp only [hneq_b, ↓reduceIte]
      have hinf_ge : ∀ j : Fin (9 ^ P.mWords), (0 : ℚ) ≤
          psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
            (fun k => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩))
            (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1, by
              unfold CompilerParams.lSig; exact ℓ.2⟩)) := fun j => by
        refine psiPolyQ_const_nonneg_lt P.mWords P.nOps (opRelList T) (wordNameIdx T)
          T.accept j.1 (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
          (fun r _ => hn ▸ wordNameIdx_lt T r) 0 _ _
          (fun k => hz_raw012 k) (fun ℓ hℓ => hz_sig_lt ℓ (by
            unfold CompilerParams.lSig; omega))
      exact Rat.cast_nonneg.mpr (Finset.le_inf' _ _ (fun j _ => hinf_ge j))
  · have hzt_it : zt i = true := bool_eq_true_of_ne_false hzt_i
    have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
      rw [hraw_eq 3]
      have h3 := permTest_jmask_slot_prop hq z Rq hJnz i 3
      have hzt3 : z i 3 = true := by simp [z, hzt_it]
      rw [hzt3] at h3; by_contra hnt
      have hp : isPureTuple P.q hq (fun r => Rq r i 3) = true :=
        bool_eq_true_of_ne_false hnt
      have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
      linarith [(hV.1 hp).2.2, (hV.2.1 h3).2.2]
    simp only [hnp3, Bool.false_eq_true, ↓reduceIte]
    by_cases hzt_m : zt (π_op mIdx i) = false
    · rw [permTest_step3_pure_marker_find_none P hq hq32 n_len π_op σ1 mIdx
        hmIdx_slot zt i hzt_it hzt_m Rq hJnz η]
      dsimp only
      have hneq_m : zt (π_op mIdx i) ≠ zt i := by rw [hzt_m, hzt_it]; decide
      by_cases hi_mov : π_op mIdx i ≠ i
      · simp [hi_mov, hneq_m]
      · simp [hi_mov]
    · have hmt : zt (π_op mIdx i) = true := bool_eq_true_of_ne_false hzt_m
      have hneq_b : ¬ (π_op mIdx i ≠ i ∧ zt (π_op mIdx i) ≠ zt i) := fun h =>
        h.2 (hmt.trans hzt_it.symm)
      simp only [hneq_b, ↓reduceIte]
      cases findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
      | none => positivity
      | some j =>
        exact Rat.cast_nonneg.mpr (psiPolyQ_const_nonneg_lt P.mWords P.nOps (opRelList T)
          (wordNameIdx T) T.accept j (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
          (fun r _ => hn ▸ wordNameIdx_lt T r) 0 _ _
          (fun k => hz_raw012 k) (fun ℓ hℓ => hz_sig_lt ℓ (by
            unfold CompilerParams.lSig; omega)))

private lemma permTest_step3_Bm_zt_pt (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (m2 : ℕ) (e0 : ℝ)
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3)
    (hM2_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m2 : ℝ) * e0)
    (zt : Fin n_len → Bool) :
    (P.eps : ℝ) * (P.K : ℝ) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i),
        (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := by
  classical
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hM2_signal0 := permTest_M2_signal0 T P hq n_len
  let C2 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))
  let B_m_moved := Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)
  let z : Fin n_len → Fin 4 → Bool := fun i s => if s = 3 then zt i else false
  have hz_valid := permTestJMask_valid P z
  have hM2_z := hM2_probe (permTestJMask P z) hz_valid
  have hpt_Rq : ∀ Rq (hJnz : permTestJMask P z Rq ≠ 0),
      (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
        (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤
      ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) -
          ((P.B : ℝ) + permTestDs P)) := by
    intro Rq hJnz
    have hraw_v := hz_valid.2.2 Rq hJnz
    have hsig0 := hM2_signal0 (fun i ℓ => (π_op ℓ i, sigRawSlot P ℓ)) σ1 π_op
      (fun _ _ => rfl) z Rq hJnz
    have hprob_sum : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
        (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
      have hrow_eq : ∀ i : Fin n_len,
          (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
          (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
                (V_empQ P.q (applyDisjointErr (fun r => C2 (Rq r) Unit.unit i ℓ) idx) : ℝ)) -
              (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
          (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) := fun i =>
        (probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
          (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) (hraw_v i)).2.1
      rw [Finset.sum_congr rfl (fun i _ => hrow_eq i), Finset.sum_add_distrib, hsig0, zero_add,
        ← Finset.mul_sum]
    rw [hprob_sum, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
    have hpsi_i : ∀ i : Fin n_len,
        (if π_op mIdx i ≠ i ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) ≤
        ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) := fun i => by
      have hpn := (probeNoiseProb_props P (fun r => Rq r i)
        (fun ℓ r => C2 (Rq r) Unit.unit i ℓ)).1
      calc
        _ = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              (if π_op mIdx i ≠ i ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) := by
            rw [← Finset.sum_mul, hpn.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left
            (permTest_step3_psi_pt T P hn hq hq32 n_len π_op σ1 mIdx hmIdx_slot zt Rq hJnz
              i η) (hpn.1 η))
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n_len)))
      (fun i _ => hpsi_i i)
    have hfil : ∑ i : Fin n_len, (if π_op mIdx i ≠ i ∧
        zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) =
        (P.K : ℝ) * ∑ i ∈ B_m_moved, (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      have h1 : ∀ i : Fin n_len, (if π_op mIdx i ≠ i ∧ zt (π_op mIdx i) ≠ zt i then
          (P.K : ℝ) else 0) =
          if i ∈ B_m_moved then
            (P.K : ℝ) * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)
          else 0 := fun i => by
        by_cases hi : π_op mIdx i ≠ i
        · have hiB : i ∈ B_m_moved := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          by_cases hne : zt (π_op mIdx i) ≠ zt i <;> simp [hi, hiB, hne]
        · have hiB : i ∉ B_m_moved := fun h => hi (Finset.mem_filter.mp h).2
          simp [hi, hiB]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hfil] at hsum_i; exact hsum_i
  have havg : (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
      (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := by
    calc
      _ = ∑ Rq, permTestJMask P z Rq * ∑ sq : Fin P.q → Unit, (∏ _r, (1 : ℝ)) *
            ((P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
              (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) := by
          simp_rw [Finset.prod_const_one, one_mul]
          have hsq1 : ∀ (c : ℝ), (∑ _sq : Fin P.q → Unit, c) = c := fun c => by simp
          simp_rw [hsq1]
          rw [← Finset.sum_mul (s := Finset.univ) (f := permTestJMask P z),
            hz_valid.1.2, one_mul]
      _ ≤ ∑ Rq, permTestJMask P z Rq * ∑ sq : Fin P.q → Unit, (∏ _r, (1 : ℝ)) *
            ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) -
                ((P.B : ℝ) + permTestDs P)) :=
          Finset.sum_le_sum (fun Rq _ => by
            by_cases hJnz : permTestJMask P z Rq = 0
            · simp [hJnz]
            · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
                mul_le_mul_of_nonneg_left (hpt_Rq Rq hJnz) (by simp))) (hz_valid.1.1 Rq))
      _ ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := hM2_z
  exact havg
-- Average `hzt_pt` over `zt : Fin n_len → Bool`: each `i ∈ B_m_moved` flips w.p. `1/2`!

lemma permTest_soundness_step3_Bm (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (m2 : ℕ) (e0 : ℝ) (_he0_nn : 0 ≤ e0)
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3)
    (hM2_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨Unit, ptUnitDist, ptHUnit,
        fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m2 : ℝ) * e0) :
    ((Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)).card : ℝ) ≤
      2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0 := by
  classical
  have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
  have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
    unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
  have hK_ge1 : (1 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.K_pos
  let B_m_moved := Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)
  have hBm_card : (B_m_moved.card : ℝ) ≤ 2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0 := by
    let pZt : (Fin n_len → Bool) → ℝ := fun _ => 1 / ((2 ^ n_len : ℕ) : ℝ)
    have hpZt : IsProbDist pZt := ⟨fun _ => by positivity, by simp [pZt]⟩
    have hzt_pt : ∀ zt : Fin n_len → Bool,
        (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
          (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤ (n_len : ℝ) * (m2 : ℝ) * e0 :=
      fun zt => permTest_step3_Bm_zt_pt T P hm hn hr hq hq32 n_len m2 e0 π_op σ1 mIdx
        hmIdx_slot hM2_probe zt
    have havg_zt : (P.eps : ℝ) * (P.K : ℝ) * ((1 / 2 : ℝ) * (B_m_moved.card : ℝ)) ≤
        (n_len : ℝ) * (m2 : ℝ) * e0 := by
      have hsum_zt := Finset.sum_le_sum (s := Finset.univ)
        (fun zt _ => mul_le_mul_of_nonneg_left (hzt_pt zt) (hpZt.1 zt))
      have hrhs : ∑ zt : Fin n_len → Bool, pZt zt * ((n_len : ℝ) * (m2 : ℝ) * e0) =
          (n_len : ℝ) * (m2 : ℝ) * e0 := by rw [← Finset.sum_mul, hpZt.2, one_mul]
      have hlhs_eq : ∑ zt : Fin n_len → Bool, pZt zt * ((P.eps : ℝ) * (P.K : ℝ) *
          ∑ i ∈ B_m_moved, (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) =
          (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved, ∑ zt : Fin n_len → Bool,
            pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
        simp_rw [mul_left_comm (pZt _), ← Finset.mul_sum]; congr 1
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have hi_half : ∀ i ∈ B_m_moved, (∑ zt : Fin n_len → Bool,
          pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) = 1 / 2 := fun i hi => by
        have hne : π_op mIdx i ≠ i := (Finset.mem_filter.mp hi).2
        let eFlip : (Fin n_len → Bool) ≃ (Fin n_len → Bool) :=
          { toFun := fun zt => Function.update zt i (!(zt i))
            invFun := fun zt => Function.update zt i (!(zt i))
            left_inv := fun zt => by ext j; by_cases hj : j = i <;> simp [hj]
            right_inv := fun zt => by ext j; by_cases hj : j = i <;> simp [hj] }
        have hcompl : (∑ zt : Fin n_len → Bool, pZt zt *
            (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) +
            (∑ zt : Fin n_len → Bool, pZt zt *
              (if eFlip zt (π_op mIdx i) ≠ eFlip zt i then (1 : ℝ) else 0)) = 1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ zt : Fin n_len → Bool,
              pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) +
              pZt zt * (if eFlip zt (π_op mIdx i) ≠ eFlip zt i then (1 : ℝ) else 0) = pZt zt := by
            intro zt; dsimp [eFlip]
            have h1_upd : Function.update zt i (!(zt i)) (π_op mIdx i) = zt (π_op mIdx i) :=
              Function.update_of_ne hne _ _
            have h2_upd : Function.update zt i (!(zt i)) i = !(zt i) :=
              Function.update_self _ _ _
            simp only [h1_upd, h2_upd]
            cases zt (π_op mIdx i) <;> cases zt i <;> simp
          simp_rw [h1, hpZt.2]
        have heq_f : (∑ zt : Fin n_len → Bool, pZt zt *
            (if eFlip zt (π_op mIdx i) ≠ eFlip zt i then (1 : ℝ) else 0)) =
            ∑ zt : Fin n_len → Bool, pZt zt *
              (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
          have h_invol : ∀ zt, eFlip (eFlip zt) = zt := fun zt => by
            ext j; by_cases hj : j = i <;> simp [eFlip, hj]
          rw [← Equiv.sum_comp eFlip]
          refine Finset.sum_congr rfl (fun zt _ => by rw [h_invol zt])
        linarith
      rw [hlhs_eq] at hsum_zt; rw [hrhs] at hsum_zt
      have hsum_h : ∑ i ∈ B_m_moved, ∑ zt : Fin n_len → Bool,
          pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * (B_m_moved.card : ℝ) := by
        rw [Finset.sum_congr rfl hi_half, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_h] at hsum_zt; exact hsum_zt
    have hmul_inv := mul_le_mul_of_nonneg_left havg_zt (le_of_lt (mul_pos hepsInv_pos (by
        norm_num : (0 : ℝ) < 2)))
    have hrew : (P.epsInv : ℝ) * 2 * ((P.eps : ℝ) * (P.K : ℝ) * ((1 / 2 : ℝ) *
        (B_m_moved.card : ℝ))) =
        (P.K : ℝ) * (B_m_moved.card : ℝ) := by
      rw [mul_assoc (P.epsInv : ℝ) 2 _, mul_comm (P.eps : ℝ) (P.K : ℝ)]
      have : (P.epsInv : ℝ) * (P.eps : ℝ) = 1 := by rw [mul_comm]; exact heps_inv
      calc (P.epsInv : ℝ) * (2 * ((P.K : ℝ) * (P.eps : ℝ) * ((1 / 2 : ℝ) * (B_m_moved.card : ℝ))))
          = ((P.epsInv : ℝ) * (P.eps : ℝ)) * (2 * (1 / 2 : ℝ)) * (P.K : ℝ) *
              (B_m_moved.card : ℝ) := by ring
        _ = _ := by rw [this]; ring
    rw [hrew] at hmul_inv
    rw [show (P.epsInv : ℝ) * 2 * ((n_len : ℝ) * (m2 : ℝ) * e0) =
      2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0 by ring] at hmul_inv
    have hle_K : (B_m_moved.card : ℝ) ≤ (P.K : ℝ) * (B_m_moved.card : ℝ) := by
      nlinarith [hK_ge1, show (0 : ℝ) ≤ (B_m_moved.card : ℝ) from Nat.cast_nonneg _]
    linarith
  exact hBm_card

end RigidityRepairAndStep4

end UMT2
