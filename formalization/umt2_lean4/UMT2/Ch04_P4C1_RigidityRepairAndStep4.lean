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
    (hzR : ∀ k, zRaw k = c) (hzS : ∀ ℓ, zSig ℓ = c)
    {u : ℕ} (hu : u < nOps) (k : Fin 3) :
    (if u = 0 then zRaw k
     else if h : 3 * (u - 1) + k.1 < 3 * (nOps - 1) + 1 then
       zSig ⟨3 * (u - 1) + k.1, h⟩
     else 0) = c := by
  by_cases hu0 : u = 0
  · simp only [hu0, ↓reduceIte]; exact hzR k
  · have hk3 : k.1 < 3 := k.2
    have hlt : 3 * (u - 1) + k.1 < 3 * (nOps - 1) + 1 := by omega
    simp only [hu0, ↓reduceIte, hlt, ↓reduceDIte]
    exact hzS ⟨3 * (u - 1) + k.1, hlt⟩

private lemma psiPolyQ_const_val (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ))
    (wordIdx : ℕ → ℕ) (accept : List Bool → Bool) (j : ℕ)
    (hrels : ∀ rel ∈ rels, rel.1 < nOps ∧ rel.2.1 < nOps ∧ rel.2.2 < nOps)
    (hwords : ∀ r < mWords, wordIdx r < nOps)
    (c : ℚ) (zRaw : Fin 3 → ℚ) (zSig : Fin (3 * (nOps - 1) + 1) → ℚ)
    (hzR : ∀ k, zRaw k = c) (hzS : ∀ ℓ, zSig ℓ = c) :
    psiPolyQ mWords nOps rels wordIdx accept j zRaw zSig =
      1 - if accept (colorMatchVec mWords j) then (1 : ℚ) else 0 := by
  unfold psiPolyQ; dsimp only; simp only [↓reduceIte]
  have hword : (∑ r : Fin mWords, if colorMatchBit j r.1 then
      ((if wordIdx r.1 = 0 then zRaw 0
        else if h : 3 * (wordIdx r.1 - 1) + (0 : Fin 3).1 < 3 * (nOps - 1) + 1 then
          zSig ⟨3 * (wordIdx r.1 - 1) + (0 : Fin 3).1, h⟩
        else 0) - zRaw 0) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero (fun r _ => by
      by_cases hb : colorMatchBit j r.1 = true
      · simp [hb]
        rw [psiPolyQ_readF_const zRaw zSig hzR hzS (hwords r.1 r.2) 0, hzR 0, sub_self]
        norm_num
      · simp [hb])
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
  rw [psiPolyQ_const_val mWords nOps rels wordIdx accept j hrels hwords c zRaw zSig hzR hzS,
    hacc]
  norm_num

private lemma permTest_binary_power_zero_row (N : ℕ) (c : ℕ → ℤ)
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
        unfold CompilerParams.wSig; split_ifs <;> omega)
    have hsplit_fin : (∑ ℓ : Fin P.lSig, if ℓ.1 < ℓ0.1 then 2 ^ ℓ.1 else 0) =
        ∑ k ∈ Finset.range ℓ0.1, 2 ^ k := by
      rw [Fin.sum_univ_eq_sum_range]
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
    | succ n ihn => rw [Finset.sum_range_succ,
        ihn]; have := Nat.one_le_two_pow (n := n); omega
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
        rw [Finset.disjoint_left]; intro i hi1 hi2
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
      rw [Finset.disjoint_left]; intro i hi1 hi2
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
        refine le_trans hsum1 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _) |>.trans' ?_)
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases hi : curr i ℓ0 = (j, r0)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte]
          have hℓ_lt : ℓ0.1 < P.lSig - m := by omega
          have h1 := Finset.single_le_sum
            (f := fun ℓ : Fin P.lSig =>
              if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ0)
          have h2 : (if ℓ0.1 < P.lSig - m ∧ curr i ℓ0 = (j, r0) then CompilerParams.wSig ℓ0.1
              else 0) = w := by
            simp only [hℓ_lt, hi, and_self, ↓reduceIte]; rfl
          rw [h2] at h1
          exact h1
        · simp [Finset.mem_filter, hi]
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
            have hlt : ℓ0.1 < P.lSig - m := by omega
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
        rw [hsplit]; have := permTest_repair_T_lt_w P m hm_le r0; omega
      have hC1 : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
      refine Nat.le_sub_of_add_le ?_; nlinarith
    · have hL_ge : C.card * w ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0 := by
        have hsum1 : C.card * w = ∑ _i ∈ C, w := by simp
        rw [hsum1]
        refine le_trans (Finset.sum_le_sum (fun i hi => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _))
        have hic := (Finset.mem_filter.mp hi).2.2
        have hlt : ℓ0.1 < P.lSig - m := by omega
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
      refine Nat.le_sub_of_add_le ?_; nlinarith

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
          have hlt : ℓ0.1 < P.lSig - m := by omega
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
              have hlt : ℓ0.1 < P.lSig - m := by omega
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
            split_ifs <;> omega))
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
          split_ifs <;> omega))
      rw [hT_eq]; omega
  have hsum_pt := Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun j _ => hpt_le r j))
  simp_rw [Finset.sum_add_distrib] at hsum_pt
  have hw_sum : (∑ r : Fin 4, ∑ j : Fin n_len, if r = r0 ∧ j ∈ omitJ then w else 0) =
      w * omitJ.card := by
    have h1 : ∀ r : Fin 4, (∑ j : Fin n_len, if r = r0 ∧ j ∈ omitJ then w else 0) =
        if r = r0 then w * omitJ.card else 0 := fun r => by
      by_cases hr : r = r0
      · subst hr; simp only [eq_self_iff_true, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]; simp [mul_comm]
      · simp [hr]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hIco : Finset.Ico (P.lSig - (m + 1)) P.lSig =
      insert ℓ0.1 (Finset.Ico (P.lSig - m) P.lSig) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : ℓ0.1 ∉ Finset.Ico (P.lSig - m) P.lSig := by
    simp only [Finset.mem_Ico]; omega
  have hprod_eq : ∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t) =
      (1 + w) * ∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t) := by
    rw [hIco, Finset.prod_insert hnot]
  rw [hw_sum, ← hcard_bo] at hsum_pt
  have hbad_cur := le_trans hbad_le hcurr_P
  rw [hprod_eq]; nlinarith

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
          rw [hc2] at hj2; exact absurd ((Finset.mem_sdiff.mp hmem).2) hj2
        · simp only [h1, h2, true_and, and_false, ↓reduceDIte] at heq
          have hk1 : i1 ∈ keptI := by
            by_contra hnk; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
          obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hk1
          have hc1 := congrArg Prod.fst (hpick_spec j1 hj1)
          rw [heq] at hc1
          have hmem := (ePair ⟨i2, h2⟩).2
          rw [hc1] at hj1; exact absurd ((Finset.mem_sdiff.mp hmem).2) hj1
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
    have h1 := hcurr_inj ℓ (Nat.zero_le _)
    have hbij : Function.Bijective (fun i : Fin n_len => (curr i ℓ).1) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h1.2, rfl⟩
    refine ⟨Equiv.ofBijective _ hbij, fun i => Prod.ext rfl (h1.1 i).symm⟩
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
        refine Finset.sum_congr rfl (fun c _ => (finset_sum_div _ _ _).symm)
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
        have hpt : ∀ tup : Fin q → Fin q, (if tup r = x then ∑ π : Equiv.Perm (Fin q),
            (if (fun r' => π r') = tup then (1 : ℝ) else 0) /
              (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0) =
            ∑ π : Equiv.Perm (Fin q), if (fun r' => π r') = tup ∧ π r = x then
              1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0 := fun tup => by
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
        rw [← Fintype.sum_equiv eS _ _ (fun π => by
          have h : (eS π r = x) ↔ (π r = y) := by
            dsimp [eS]; rw [Equiv.trans_apply, Equiv.apply_eq_iff_eq_symm_apply]; simp
          simp [h])]
      have hsum1 : (∑ y : Fin q, ∑ π : Equiv.Perm (Fin q), if π r = y then (1 : ℝ) else 0) =
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by rw [Finset.sum_comm]; simp
      rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul] at hsum1
      rw [div_eq_div_iff hc_pos.ne' hqR.ne', one_mul]; exact hsum1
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
                  rw [hcr] at hrx
                  rw [← hct]; ext _; exact hrx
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
      · simp only [hg, ↓reduceIte]; refine Finset.prod_congr rfl (fun i _ =>
          Finset.prod_congr rfl (fun s _ => by simp [hg i s]))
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
    simp_rw [hfac_i, Finset.prod_const, Finset.card_fin, ← pow_mul, one_div_pow, Nat.cast_pow]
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
    (hraw : isPureTuple P.q (lt_of_lt_of_le (by norm_num) P.q_ge_32) raw_ℓ = true ∨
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
      exact_mod_cast ((hVC.2.2.2 r (C_ℓ r + alt.1)).1).1
    have hsum_ge : (P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) ≤
        ∑ r : Fin P.q, ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
          (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := by
      have h1 : ∀ r, ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) ≤
          ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
            (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := fun r => by
        calc
          _ = ∑ _alt : { a : Fin P.q // a.1 ≠ 0 }, ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) := by
                simp [hcard_alt]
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
      field_simp [hqm1_pos.ne', hqR.ne']; ring
    rw [hrew1] at hmul_ge
    have hq_d := hdp.2.1
    have hq_d2 : 2 * permTestDeltaL P ℓ ≤ 1 / (2 * (P.q : ℝ)) := by
      have h1 : (P.q : ℝ) * (4 * permTestDeltaL P ℓ) < 1 := by linarith
      rw [le_div_iff₀ (by positivity : 0 < 2 * (P.q : ℝ))]
      linarith
    linarith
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
      exact_mod_cast ((hVC.2.2.2 r (C_ℓ r + alt.1)).2.1 hC (halt_ne r alt)).1
    dsimp [t_sig]; rw [hsum_split, hVR0, hVC0]
    simp_rw [hVs, Finset.sum_const, hcard_alt, Finset.card_fin, nsmul_eq_mul]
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
        ext ℓ r; exact (congrFun (hsame r) ℓ).symm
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
          simp only [hr0, and_self, ↓reduceIte] at hle; exact hle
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
            have hb2 : (probeHeightQ T P _ : ℝ) < 2 * (P.B : ℝ) := by exact_mod_cast hpb.2
            have ha0 : (0 : ℝ) < (probeHeightQ T P _ : ℝ) := Rat.cast_pos.mpr hpa.1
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
    have hswap1 : (∑ Rq, J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) * ∑ i : Fin n_len,
        2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ i : Fin n_len,
          ∑ Rq, J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun Rq _ => ?_)
      rw [Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    have hrole : ∀ r i, (∑ Rq, J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
        (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
          then (1 : ℝ) else 0)) =
        ∑ R : Fin n_len → Fin 4 → Fin P.q, ∑ s : S_t,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * pS s *
          (if (fun ℓ => C_a R s i ℓ) ≠ (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := by
      intro r i
      have hm_sq : ∀ Rq, (∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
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
      have hpt_Rq : ∀ Rq, J Rq * ∑ s : S_t, pS s *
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

private lemma permTest_read1 (P : CompilerParams)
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
  · have hnot : ¬ (1 ≤ u) := by omega
    simp only [hu0, ↓reduceIte, hnot, ↓reduceDIte]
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
      simp only [hzp, hzr, Bool.false_eq_true, ↓reduceIte]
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
        linarith [hpr_self.2.1 hC_l, hVCl]
      have hVR0 : (V_empQ P.q raw_ℓ : ℝ) = 0 := by exact_mod_cast (hV_raw.1 hz_raw).1
      rw [show (∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
          (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ =
          ((∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
            permTestDeltaL P ℓ) - (V_empQ P.q raw_ℓ : ℝ) from by ring, hsum_lat, hVR0, ha_eq]
      simp only [hzp, hzr, Bool.false_eq_true, ↓reduceIte]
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
  have hpt : ∀ i ℓ, (P.aSig ℓ.1 : ℝ) * _ = 64 * (CompilerParams.wSig ℓ.1 : ℝ) *
      ((if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0) -
        (if z (π_fn ℓ i) (sigRawSlot P ℓ) then (1 : ℝ) else 0)) := fun i ℓ => by
    have h1 := (hdet_sig_eval p_fn σ_fn z Rq hJnz i ℓ).2.2
    rw [hp_eq i ℓ] at h1; exact h1
  simp_rw [hpt, mul_sub]; rw [Finset.sum_comm]; simp_rw [Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero (fun ℓ _ => ?_)
  have hbi := (Equiv.sum_comp (π_fn ℓ) (fun i =>
    64 * (CompilerParams.wSig ℓ.1 : ℝ) *
      (if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0))).symm
  dsimp only at hbi; rw [hbi, sub_self]

private lemma permTest_aff_unique (P : CompilerParams) (hq : 0 < P.q)
    (j1 j2 γ1 γ2 : ℕ) (hj1 : j1 < 9 ^ P.mWords) (hj2 : j2 < 9 ^ P.mWords) (hne : j1 ≠ j2) :
    (Finset.univ.filter (fun t : Fin P.q =>
      affineMarker P.q j1 γ1 t.1 = affineMarker P.q j2 γ2 t.1)).card ≤ P.q / 2 := by
  have h9_lt : 9 ^ P.mWords < P.q / 2 := by
    have h := P.q_ge_two_nine
    have h5 := P.five_le_kPow
    have hne : 2 * 9 ^ P.mWords ≠ P.q := by
      intro heq
      rcases Nat.eq_zero_or_pos P.mWords with hm0 | hm_pos
      · unfold CompilerParams.q at heq
        rw [hm0, pow_zero, mul_one] at heq
        have : 2 ^ 5 ≤ 2 ^ P.kPow := Nat.pow_le_pow_right (by omega) h5
        omega
      · have h3_lhs : 3 ∣ 2 * 9 ^ P.mWords :=
          dvd_mul_of_dvd_right (dvd_pow (by decide : 3 ∣ 9) hm_pos.ne') 2
        rw [heq] at h3_lhs
        unfold CompilerParams.q at h3_lhs
        have hcop : Nat.Coprime 3 (2 ^ P.kPow) := Nat.Coprime.pow_right _ (by decide)
        have h1 : 3 ∣ 1 := by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd (dvd_refl 3) h3_lhs
        omega
    omega
  have heven : 2 ∣ P.q := by
    unfold CompilerParams.q
    obtain ⟨k, hk⟩ : ∃ k, P.kPow = k + 1 := ⟨P.kPow - 1, by have := P.five_le_kPow; omega⟩
    rw [hk, pow_succ]; exact dvd_mul_left 2 _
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
    ext; by_contra hne
    have hlt : mIdx.1 < P.lSig - 1 := by have := mIdx.2; omega
    have hs := hmIdx_slot
    unfold sigRawSlot at hs
    simp only [hlt, ↓reduceDIte, Fin.ext_iff] at hs
    omega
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
  have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨of_decide_eq_true h3, rfl⟩
  have hmp : z (π_op mIdx i) (sigRawSlot P mIdx) = false := by
    rw [hmIdx_slot]; simp [z, hzt_m]
  have hmp_p := (maskSlotDist_props hq (z (π_op mIdx i) (sigRawSlot P mIdx))).2.2
    _ (by intro h0; apply hJnz; unfold permTestJMask
          exact Finset.prod_eq_zero (Finset.mem_univ _)
            (Finset.prod_eq_zero (Finset.mem_univ _) h0))
  rw [hmp] at hmp_p
  have hc_const : ∀ r : Fin P.q, C2 (Rq r) Unit.unit i mIdx =
      C2 (Rq ⟨0, hq⟩) Unit.unit i mIdx := fun r => by
    dsimp [C2]; rw [(of_decide_eq_true hmp_p) r, (of_decide_eq_true hmp_p) ⟨0,
        hq⟩]
  let r_c : Fin P.q := match η.1 mIdx with | none => ⟨0, hq⟩ | some (r, _) => r
  let t_err : Fin P.q := Rq r_c i 3
  let c0 : ℕ := (C2 (Rq ⟨0, hq⟩) Unit.unit i mIdx).1
  have hobs_c0 : ∀ t : Fin P.q, t ≠ t_err → probeObservedMarker P xs t.1 =
      c0 := by
    intro t ht
    obtain ⟨r, hr⟩ := h3_bij.2 t
    have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
    have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
      intro r'; have := congrFun (hraw_eq 3) r'
      dsimp only at this; rw [this]; constructor <;> intro h
      · exact h3_bij.1 (hr.symm ▸ Fin.ext h).symm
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
          have := List.mem_take_iff_getElem.mp hr'
          rcases this with ⟨_, _, hkr⟩
          simp only [List.getElem_finRange, Fin.ext_iff] at hkr
          omega
        have hne' : r' ≠ r := fun h => by subst h; omega
        rw [Bool.not_eq_true, decide_eq_false_iff_not, huniq r']; exact hne'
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
  have hnear_PL := permTest_near_PL P hq
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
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
    rw [hprob_sum]; refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
    have hpsi_i : ∀ i : Fin n_len,
        (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) ≤
        ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
      intro i
      have hpn := (probeNoiseProb_props P (fun r => Rq r i)
        (fun ℓ r => C2 (Rq r) Unit.unit i ℓ)).1
      have hpt_η : ∀ η : ProbeNoiseSpace P,
          (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) ≤
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η) : ℝ) := by
        intro η
        unfold probePsiQ
        set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C2 (Rq r) Unit.unit i ℓ) η
        have hnear : ∀ ℓ : Fin P.lSig,
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
            F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) =
              if z (π_op ℓ i) (sigRawSlot P ℓ) then 1 else 0 := fun ℓ => by
          have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
              applyDisjointErr (fun r => C2 (Rq r) Unit.unit i ℓ) (η.1 ℓ) := by
            ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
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
          have hk := (maskSlotDist_props hq (z i ⟨k.1, by omega⟩)).2.2 _ (by
            intro h0; apply hJnz; unfold permTestJMask
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) h0))
          have hzf : z i ⟨k.1, by omega⟩ = false := by
            dsimp [z]; split_ifs with hs; exfalso; exact absurd (congrArg Fin.val hs) (by
                omega); rfl
          rw [hzf] at hk; exact ((V_empQ_pure_latin_and_err hq32 _).1 hk).2.2
        have hz_sig_lt : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1), ℓ.1 < P.lSig - 1 →
            F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                by unfold CompilerParams.lSig; exact ℓ.2⟩) = 0 :=
          fun ℓ hlt => by
            rw [(hnear _).2]
            have hs_lt3 : sigRawSlot P ⟨ℓ.1,
                by unfold CompilerParams.lSig; exact ℓ.2⟩ ≠ 3 := by
              unfold sigRawSlot; simp only [hlt, ↓reduceDIte, Fin.ext_iff]; omega
            simp [z, hs_lt3]
        have hmIdx_F : F_empQ P.q (fun r => mainSig P (xs r).1 mIdx) =
            if zt (π_op mIdx i) then 1 else 0 := by
          rw [(hnear mIdx).2, hmIdx_slot]; dsimp [z]; simp
        simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hzt_i : zt i = false
        · have hpure3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = true := by
            rw [hraw_eq 3]
            have h3 := (maskSlotDist_props hq (z i 3)).2.2 _ (by
              intro h0; apply hJnz; unfold permTestJMask
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (Finset.prod_eq_zero (Finset.mem_univ 3) h0))
            have hzf : z i 3 = false := by simp [z, hzt_i]
            rw [hzf] at h3; exact h3
          simp only [hpure3, ↓reduceIte]
          by_cases hzt_m : zt (π_op mIdx i) = true
          · rw [hmIdx_F]
            by_cases hiB : i ∈ B_m_moved <;> simp [hzt_m, hzt_i, hiB]
          · have hmf : zt (π_op mIdx i) = false := Bool.eq_false_iff.mpr hzt_m
            have hzero_F : F_empQ P.q (fun r => mainSig P (xs r).1 mIdx) = 0 := by
              rw [hmIdx_F, hmf]; simp
            have hne1 : (0 : ℚ) ≠ 1 := by norm_num
            rw [hzero_F]; simp only [hne1, ↓reduceIte]
            have hneq_b : ¬ (i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i) := fun h =>
              h.2 (hmf.trans hzt_i.symm)
            simp only [hneq_b, ↓reduceIte]
            have hinf_ge : ∀ j : Fin (9 ^ P.mWords), (0 : ℚ) ≤
                psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
                  (fun k => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩))
                  (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1, by
                    unfold CompilerParams.lSig; exact ℓ.2⟩)) := fun j => by
              refine psiPolyQ_const_nonneg P.mWords P.nOps (opRelList T) (wordNameIdx T)
                T.accept j.1 (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
                (fun r _ => hn ▸ wordNameIdx_lt T r) 0 _ _
                (fun k => hz_raw012 k) (fun ℓ => hz_sig_lt ℓ (by
                  have hℓ := ℓ.2; unfold CompilerParams.lSig; omega))
            exact_mod_cast Finset.le_inf' _ _ (fun j _ => hinf_ge j)
        · have hzt_it : zt i = true := bool_eq_true_of_ne_false hzt_i
          have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
            rw [hraw_eq 3]
            have h3 := (maskSlotDist_props hq (z i 3)).2.2 _ (by
              intro h0; apply hJnz; unfold permTestJMask
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (Finset.prod_eq_zero (Finset.mem_univ 3) h0))
            have hzt3 : z i 3 = true := by simp [z, hzt_it]
            rw [hzt3] at h3; by_contra hnt
            have hp : isPureTuple P.q hq (fun r => Rq r i 3) = true :=
              bool_eq_true_of_ne_false hnt
            have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
            linarith [(hV.1 hp).2.2, (hV.2.1 h3).2.2]
          simp only [hnp3, Bool.false_eq_true, ↓reduceIte]
          by_cases hzt_m : zt (π_op mIdx i) = false
          · -- Pure marker on Latin slot `3`: `findAffineDatum = none` -> `+K`
            rw [permTest_step3_pure_marker_find_none P hq hq32 n_len π_op σ1 mIdx
              hmIdx_slot zt i hzt_it hzt_m Rq hJnz η]; split_ifs <;> simp
          · have hmt : zt (π_op mIdx i) = true := bool_eq_true_of_ne_false hzt_m
            have hneq_b : ¬ (i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i) := fun h =>
              h.2 (hmt.trans hzt_it.symm)
            simp only [hneq_b, ↓reduceIte]
            cases findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
            | none => positivity
            | some j =>
              exact_mod_cast psiPolyQ_const_nonneg P.mWords P.nOps (opRelList T)
                (wordNameIdx T) T.accept j (fun rel hrel => hn ▸ opRelList_lt T rel hrel)
                (fun r _ => hn ▸ wordNameIdx_lt T r) 0 _ _
                (fun k => hz_raw012 k) (fun ℓ => hz_sig_lt ℓ (by
                  have hℓ := ℓ.2; unfold CompilerParams.lSig; omega))
      calc
        _ = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) := by
            rw [← Finset.sum_mul, hpn.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (hpt_η η) (hpn.1 η))
    have hsum_i := Finset.sum_le_sum (fun i _ => hpsi_i i)
    have hfil : ∑ i : Fin n_len, (if i ∈ B_m_moved ∧
        zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) =
        (P.K : ℝ) * ∑ i ∈ B_m_moved, (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ B_m_moved)]
      have h0 : ∑ i ∈ Finset.univ \ B_m_moved,
          (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
      rw [h0, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => by
        simp only [hi, true_and]; split_ifs <;> ring)
    rw [hfil] at hsum_i
    have hm := mul_le_mul_of_nonneg_left hsum_i heps_pos.le
    rw [← mul_assoc] at hm; exact hm
  have havg : (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
      (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := by
    calc
      _ = ∑ Rq, permTestJMask P z Rq * ∑ sq : Fin P.q → Unit, (∏ _r, (1 : ℝ)) *
            ((P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
              (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_mul, hz_valid.1.2, one_mul]; simp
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
            rw [Function.update_of_ne hne, Function.update_self]
            cases zt (π_op mIdx i) <;> cases zt i <;> simp
          simp_rw [h1, hpZt.2]
        have heq_f : (∑ zt : Fin n_len → Bool, pZt zt *
            (if eFlip zt (π_op mIdx i) ≠ eFlip zt i then (1 : ℝ) else 0)) =
            ∑ zt : Fin n_len → Bool, pZt zt *
              (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
          rw [← Equiv.sum_comp eFlip]
          refine Finset.sum_congr rfl (fun zt _ => by simp only [pZt])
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
    have hlt : mIdx.1 < P.lSig - 1 := by have := mIdx.2; omega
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
      intro t ht; obtain ⟨r, hr⟩ := h3_bij.2 t
      have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
      have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
        intro r'; have := congrFun (hraw_eq 3) r'
        dsimp only at this; rw [this]; constructor <;> intro h
        · exact h3_bij.1 (hr.symm ▸ Fin.ext h).symm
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
            rcases List.mem_take_iff_getElem.mp hr' with ⟨_, _, hkr⟩
            simp only [List.getElem_finRange, Fin.ext_iff] at hkr
            omega
          have hne' : r' ≠ r := fun h => by subst h; omega
          rw [Bool.not_eq_true, decide_eq_false_iff_not, huniq r']; exact hne'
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
      intro t ht; obtain ⟨r, hr⟩ := h3_bij.2 t
      have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
      have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
        intro r'; have := congrFun (hraw_eq 3) r'
        dsimp only at this; rw [this]; constructor <;> intro h
        · exact h3_bij.1 (hr.symm ▸ Fin.ext h).symm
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
            rcases List.mem_take_iff_getElem.mp hr' with ⟨_, _, hkr⟩
            simp only [List.getElem_finRange, Fin.ext_iff] at hkr
            omega
          have hne' : r' ≠ r := fun h => by subst h; omega
          rw [Bool.not_eq_true, decide_eq_false_iff_not, huniq r']; exact hne'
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
  · rw [Bool.not_eq_true]
    by_contra hne
    have hany : (List.range P.q).any (fun γ => decide (P.q - 1 ≤ ((List.range P.q).filter
        (fun t => affineMarker P.q j' γ t = probeObservedMarker P xs t)).length)) = true :=
      bool_eq_true_of_ne_false hne
    rw [List.any_eq_true] at hany; rcases hany with ⟨γ', hγ', hlen⟩
    have hlt : j' < j_i i := by
      rcases List.mem_take_iff_getElem.mp hj' with ⟨_, _, hkj⟩
      simp only [List.getElem_range] at hkj; omega
    have hbad := hno_other j' (lt_trans hlt (hjγ_lt i).1) hlt.ne γ' (List.mem_range.mp hγ')
    have hge := of_decide_eq_true hlen; omega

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
  have hnear_PL := permTest_near_PL P hq
  have hread1 := permTest_read1 P
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  have hM2_signal0 := permTest_M2_signal0 T P hq n_len
  let C4 : (Fin n_len → Fin 4 → Fin P.q) → Unit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  let ν : ℝ := (m4 : ℝ) * (P.epsInv : ℝ) * e0
  let π_op0 := ptP0 P π_op3
  let zBool := ptZB
  let zBoolQ := ptZBQ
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
    have hpsi_eq : ∀ (i : Fin n_len) (η : ProbeNoiseSpace P),
        (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η) : ℝ) =
        (if i ∈ D_fail_set then (1 : ℝ) else 0) +
        (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
          (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBool (z0 i)) ^ 2 else 0) +
        ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) * _) +
         (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) * _) +
         (∑ rc : Fin P.mWords × Fin 3, _)) := by
      intro i η
      unfold probePsiQ
      set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C4 (Rq r) Unit.unit i ℓ) η
      have hnear : ∀ ℓ : Fin P.lSig,
          isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
          F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) =
            if z (π_op3 ℓ i) (sigRawSlot P ℓ) then 1 else 0 := fun ℓ => by
        have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
            applyDisjointErr (fun r => C4 (Rq r) Unit.unit i ℓ) (η.1 ℓ) := by
          ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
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
        have hk := (maskSlotDist_props hq (z i ⟨k.1, by omega⟩)).2.2 _ (by
          intro h0; apply hJnz; unfold permTestJMask
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) h0))
        cases hz_k : z i ⟨k.1, by omega⟩
        · simp only [hz_k, Bool.false_eq_true, ↓reduceIte] at hk
          simp [zBoolQ, ptZBQ, hz_k, ((V_empQ_pure_latin_and_err hq32 _).1 hk).2.2]
        · simp only [hz_k, ↓reduceIte] at hk
          simp [zBoolQ, ptZBQ, hz_k, ((V_empQ_pure_latin_and_err hq32 _).2.1 hk).2.2]
      have hlat3 : isLatinTuple P.q (fun r => Rq r i 3) = true :=
        (maskSlotDist_props hq true).2.2 _ (by
          intro h0; apply hJnz; unfold permTestJMask
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (Finset.prod_eq_zero (Finset.mem_univ 3) (by simpa [z] using h0)))
      have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
        (Fintype.bijective_iff_surjective_and_card _).mpr ⟨of_decide_eq_true hlat3, rfl⟩
      have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
        rw [hraw_eq 3]; by_contra hnt
        have hp : isPureTuple P.q hq (fun r => Rq r i 3) = true :=
          bool_eq_true_of_ne_false hnt
        have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
        linarith [(hV.1 hp).2.2, (hV.2.1 hlat3).2.2]
      -- FindAffineDatum returns `some (j_i i)` even with 1 error!
      have hfind_j := permTest_step4_find_j P hq hq32 n_len π_op3 σ4 mIdx hmIdx_slot
        hπ3_mIdx j_i γ_i hjγ_lt hσ4_mIdx Rq i η h3_bij
      dsimp only [C4] at hfind_j
      simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp3, hfind_j]
      unfold psiPolyQ; dsimp only; simp only [↓reduceIte]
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
        rw [hread1 _ _ u hu k]; split_ifs with h1u
        · have hlt_m : 3 * (u - 1) + k.1 < P.lSig - 1 := by
            have : u - 1 ≤ P.nOps - 2 := by omega
            have : k.1 ≤ 2 := by omega
            unfold CompilerParams.lSig; omega
          have hℓ_eq := (hnear ⟨3 * (u - 1) + k.1, by unfold CompilerParams.lSig; omega⟩).2
          have hs_eq : sigRawSlot P ⟨3 * (u - 1) + k.1, by unfold CompilerParams.lSig; omega⟩ =
              ⟨k.1, by omega⟩ := by
            unfold sigRawSlot; simp only [hlt_m, ↓reduceDIte]
            ext; omega
          rw [hℓ_eq, hs_eq]
          have hπ_eq : π_op0 u k i = π_op3 ⟨3 * (u - 1) + k.1, by
              unfold CompilerParams.lSig; omega⟩ i := by
            dsimp [π_op0, ptP0]; simp only [h1u, hlt_m, and_self, ↓reduceDIte]
          rw [hπ_eq]; fin_cases k <;> simp [z, zBoolQ, ptZBQ]
        · rw [hz_raw_eq k]
          have hπ0 : π_op0 u k i = i := by
            have hu0 : u = 0 := by omega
            subst hu0; simp [π_op0, ptP0]
          rw [hπ0]; fin_cases k <;> simp [z, zBoolQ, ptZBQ]
      have hpsi_eq_Q : probePsiQ T P xs =
          (if i ∈ D_fail_set then (1 : ℚ) else 0) +
          (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
            (zBoolQ (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBoolQ (z0 i)) ^ 2 else 0) +
          ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
              (zBoolQ (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
                  zBoolQ (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
                zBoolQ (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBoolQ (z1 i))) +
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
                  cEq * zBoolQ (z0 i) * (zBoolQ (z1 i) - zBoolQ (z2 i))))) := by
        unfold psiPolyQ; dsimp only; simp only [↓reduceIte]
        have h0_eq : ∀ k : Fin 3, F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩) =
            zBoolQ (match k with | 0 => z0 i | 1 => z1 i | 2 => z2 i) := fun k => by
          rw [hz_raw_eq k]; fin_cases k <;> simp [z]
        have hacc : (1 - if T.accept (colorMatchVec P.mWords (j_i i)) then (1 : ℚ) else 0) =
            if i ∈ D_fail_set then 1 else 0 := by
          by_cases ha : T.accept (colorMatchVec P.mWords (j_i i)) = true <;>
            simp [D_fail_set, ptDFail, ha]
        rw [hacc]
        congr 1; congr 1
        · congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
          by_cases hb : colorMatchBit (j_i i) r.1
          · simp [hb]; rw [hread_eq _ (wordNameIdx_lt T r.1) 0, h0_eq 0]
          · simp [hb]
        · congr 1
          · congr 1
            · refine Finset.sum_congr rfl (fun idx _ => ?_)
              have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
              rw [hread_eq _ hlt.1 0, hread_eq _ hlt.2.1 1, hread_eq _ hlt.2.2 0, h0_eq 1]
            · refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [hread_eq u.1 u.2 0, hread_eq u.1 u.2 2, h0_eq 0, h0_eq 2]
          · refine Finset.sum_congr rfl (fun rc _ => ?_)
            have hw := wordNameIdx_lt T rc.1.1
            rw [hread_eq _ hw 0, hread_eq _ hw 1, hread_eq _ hw 2, h0_eq 0, h0_eq 1, h0_eq 2]
      rw [hpsi_eq_Q]
      have hz_cast : ∀ b : Bool, ((zBoolQ b : ℚ) : ℝ) = zBool b := fun b => by
        cases b <;> simp [zBoolQ, ptZBQ, zBool]
      push_cast; simp_rw [hz_cast]
      have h0_pi : ∀ k : Fin 3, π_op0 0 k i = i := fun k => by simp [π_op0, ptP0]
      simp only [h0_pi]
      have hite_c : ∀ b : Prop, ∀ [Decidable b], ((if b then (1 : ℚ) else 0 : ℚ) : ℝ) =
          if b then (1 : ℝ) else 0 := fun _ => by split_ifs <;> norm_num
      simp_rw [hite_c]; rfl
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
          ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) * _) +
           (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) * _) +
           (∑ rc : Fin P.mWords × Fin 3, _)) := fun i => by
        have hpn := (probeNoiseProb_props P (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) Unit.unit i ℓ)).1
        simp_rw [hpsi_eq i, ← Finset.sum_mul, hpn.2, one_mul]
      rw [Finset.sum_congr rfl (fun i _ => hpt_i i)]
      simp_rw [Finset.sum_add_distrib]
      have hD_eq : ∑ i : Fin n_len, (if i ∈ D_fail_set then (1 : ℝ) else 0) = D_fail := by
        simp [D_fail]
      rw [hD_eq]; dsimp [Z_fn, ptZFn, C_fn, ptCFn]
      rw [show ptP0 P π_op3 = π_op0 from rfl, show ptZB = zBool from rfl]
      simp_rw [Finset.sum_add_distrib]
      simp only [show ∀ k : Fin 3, ∀ i, π_op0 0 k i = i from fun _ _ => by simp [π_op0, ptP0]]
      ring
    rw [hsum_i]
  have havg : (P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2) ≤ (n_len : ℝ) * (m4 : ℝ) *
      e0 := by
    calc
      _ = ∑ Rq, permTestJMask P z Rq * ∑ _sq : Fin P.q → Unit, (∏ _r, (1 : ℝ)) *
            ((P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2)) := by
          rw [← Finset.sum_mul, hz_valid.1.2, one_mul]; simp
      _ ≤ ∑ Rq, permTestJMask P z Rq * ∑ _sq : Fin P.q → Unit, (∏ _r, (1 : ℝ)) *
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
  rw [hrew] at hm; exact le_trans hm (le_of_eq (by dsimp [ν]; ring))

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
    rw [← Finset.sum_add_distrib]
    simp_rw [add_add_add_comm, ← Finset.sum_add_distrib]
    have hrel : (∑ i : Fin n_len, ∑ idx : Fin (opRelList T).length,
        (((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (!(z1 (π_op0 (opRelList T)[idx].2.1 1 i))) -
          zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (!(z1 (π_op0 0 1 i)))) +
         ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
          zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i))))) = 0 := by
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
      dsimp only at hbi1 hbi2; rw [hbi1, hbi2, sub_self, mul_zero]
    have hdiag : (∑ i : Fin n_len, ∑ u : Fin P.nOps,
        (((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
            (zBool (z0 (π_op0 u.1 0 i)) * zBool (!(z2 (π_op0 u.1 2 i))) -
              zBool (z0 (π_op0 0 0 i)) * zBool (!(z2 (π_op0 0 2 i)))) +
         ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
            (zBool (z0 (π_op0 u.1 0 i)) * zBool (z2 (π_op0 u.1 2 i)) -
              zBool (z0 (π_op0 0 0 i)) * zBool (z2 (π_op0 0 2 i))))) = 0 := by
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
      dsimp only at hbi1 hbi2; rw [hbi1, hbi2, sub_self, mul_zero]
    have hcol : (∑ i : Fin n_len, ∑ rc : Fin P.mWords × Fin 3,
        (((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                (zBool (!(z1 (π_op0 (wordNameIdx T rc.1.1) 1 i))) -
                  zBool (!(z2 (π_op0 (wordNameIdx T rc.1.1) 2 i)))) -
              (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 0 0 i)) *
                (zBool (!(z1 (π_op0 0 1 i))) - zBool (!(z2 (π_op0 0 2 i))))) +
         ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
                  zBool (z2 (π_op0 (wordNameIdx T rc.1.1) 2 i))) -
              (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 0 0 i)) *
                (zBool (z1 (π_op0 0 1 i)) - zBool (z2 (π_op0 0 2 i)))))) = 0 :=
      Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by rw [hnot, hnot, hnot,
          hnot]; ring))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hrel, hdiag, hcol]; ring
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
      · simp only [hcb, ↓reduceIte, true_and]
        by_cases hne : π_op0 (wordNameIdx T r.1) 0 k ≠ k
        · simp only [hne, ↓reduceIte]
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
          have heq_eF : (∑ z0, pZ0 z0 * (zBool (eF z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (eF z0 k)) ^ 2) = ∑ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (z0 k)) ^ 2 := by
            rw [← Equiv.sum_comp eF]; refine Finset.sum_congr rfl (fun z0 _ => by
              simp only [pZ0])
          linarith
        · have heq : π_op0 (wordNameIdx T r.1) 0 k = k := not_not.mp hne
          simp [hne, heq]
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
    have hz20 : ∀ i, zBool false = 0 := fun _ => rfl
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
        dsimp only at h1 h2; rw [h1, h2, hπ01]
        simp only [Equiv.apply_symm_apply, Equiv.Perm.one_apply]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [c_row, ptCRow]; rw [show ptP0 P π_op3 = π_op0 from rfl]
        simp only [idx.2, ↓reduceDIte, Fin.getElem_fin]
        have hz_c : ∀ b : Bool, ((if b then (1 : ℤ) else 0 : ℤ) : ℝ) = zBool b := fun b => by
          cases b <;> simp [zBool, ptZB]
        push_cast; rw [hz_c, hz_c]; ring
      simp_rw [hidx]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    have hcol_eq : (∑ i : Fin n_len, ∑ rc : Fin P.mWords × Fin 3,
        ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
          ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
              (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) - 0) -
            (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 0 0 i)) * (zBool (z1 (π_op0 0 1 i)) - 0))) =
        ∑ k : Fin n_len, zBool (z0 k) * ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) *
            (c_row z1 k ((opRelList T).length + P.nOps + t) : ℝ) := by
      rw [Finset.sum_comm]
      have hrc : ∀ rc : Fin P.mWords × Fin 3,
          (∑ i : Fin n_len, ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 +
              rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) - 0) -
              (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 0 0 i)) * (zBool (z1 (π_op0 0 1 i)) - 0))) =
          ∑ k : Fin n_len, zBool (z0 k) *
            (((2 ^ ((opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)) : ℕ) : ℝ) *
              (c_row z1 k ((opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)) : ℝ)) := by
        intro rc; simp_rw [sub_zero, mul_sub, Finset.sum_sub_distrib]
        have hπ00 : π_op0 0 0 = 1 := by simp [π_op0, ptP0]
        have hπ01 : π_op0 0 1 = 1 := by simp [π_op0, ptP0]
        have h1 := (Equiv.sum_comp (π_op0 (wordNameIdx T rc.1.1) 0).symm (fun i =>
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
              zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i))))).symm
        dsimp only at h1; rw [h1, hπ00, hπ01]
        simp only [Equiv.apply_symm_apply, Equiv.Perm.one_apply]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
        let m := (opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)
        have hm1 : ¬ m < (opRelList T).length := by omega
        have hm2 : ¬ m < (opRelList T).length + P.nOps := by omega
        have hm3 : m < N_tot := by dsimp [m, N_tot]; have := rc.1.2; have := rc.2.2; omega
        have hdiv : (m - ((opRelList T).length + P.nOps)) / 3 = rc.1.1 := by
          dsimp [m]; have := rc.2.2
          rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
            Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt rc.2.2, zero_add]
        have hmod : (⟨(m - ((opRelList T).length + P.nOps)) % 3,
            Nat.mod_lt _ (by omega)⟩ : Fin 3) = rc.2 := by
          ext; dsimp [m]; rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rc.2.2]
        dsimp only [N_tot] at hm3; dsimp [c_row, ptCRow]
        rw [show ptP0 P π_op3 = π_op0 from rfl]
        simp only [hm1, hm2, hm3, ↓reduceDIte]
        rw [hdiv, hmod]
        have hz_c : ∀ b : Bool, ((if b then (1 : ℤ) else 0 : ℤ) : ℝ) = zBool b := fun b => by
          cases b <;> simp [zBool, ptZB]
        have hi_c : ∀ p : Prop, ∀ [Decidable p], ((if p then (1 : ℤ) else 0 : ℤ) : ℝ) =
            if p then (1 : ℝ) else 0 := fun _ => by split_ifs <;> norm_num
        push_cast; rw [hz_c, hz_c, hi_c, hi_c]
        rw [show (opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1 = m from by dsimp [m]; omega]
        ring
      simp_rw [hrc]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]; congr 1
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
    simp_rw [Finset.sum_add_distrib, hrel_eq, hcol_eq, ← Finset.sum_add_distrib, ← mul_add,
        ← hrow_split]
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
        simp only [Bool.false_eq_true, ↓reduceIte, abs_of_neg hlt]; ring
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
      refine hrow_nz (fun _ => true) k ⟨m0, by dsimp [m0, N_tot]; have := r.2; have := d.2;
          omega, ?_⟩
      have hm1 : ¬ m0 < (opRelList T).length := by omega
      have hm2 : ¬ m0 < (opRelList T).length + P.nOps := by omega
      have hm3 : m0 < N_tot := by dsimp [m0, N_tot]; have := r.2; have := d.2; omega
      have hdiv : (m0 - ((opRelList T).length + P.nOps)) / 3 = r.1 := by
        dsimp [m0]; have := d.2
        rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
          Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt d.2, zero_add]
      have hmod : (⟨(m0 - ((opRelList T).length + P.nOps)) % 3,
          Nat.mod_lt _ (by omega)⟩ : Fin 3) = d := by
        ext; dsimp [m0]; rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.2]
      dsimp only [N_tot] at hm3; dsimp [c_row, ptCRow]
      rw [show ptP0 P π_op3 = π_op0 from rfl]
      simp only [hm1, hm2, hm3, ↓reduceDIte]
      rw [hdiv, hmod, hfix]
      have hne_p : (colorPairAt (j_i k) r.1).2 ≠ d := by
        intro h; apply Bool.eq_false_iff.mp hcb
        unfold colorMatchBit; rw [decide_eq_true_eq]; exact h.symm
      have heq_p : (colorPairAt (j_i k) r.1).1 = d := rfl
      dsimp only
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
        · simp only [hneq, ↓reduceIte]; refine hrow_nz z1 k ⟨idx.1, by omega, ?_⟩
          dsimp [c_row, ptCRow]; rw [show ptP0 P π_op3 = π_op0 from rfl]
          simp only [idx.2, ↓reduceDIte, Fin.getElem_fin]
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
            dsimp [eF]; rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
            cases z1 pA <;> cases z1 pB <;> simp
          simp_rw [h1, hpZ1.2]
        have heq_f : (∑ z1, pZ1 z1 * (if eF z1 pA ≠ eF z1 pB then (1 : ℝ) else 0)) =
            ∑ z1, pZ1 z1 * (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) := by
          rw [← Equiv.sum_comp eF]; refine Finset.sum_congr rfl (fun z1 _ => by simp only [pZ1])
        linarith
      calc (1 / 2 : ℝ) = _ := hprob_half.symm
        _ ≤ _ := Finset.sum_le_sum (s := Finset.univ)
            (fun z1 _ => mul_le_mul_of_nonneg_left (hge z1) (hpZ1.1 z1))
    have hsum_S : (1 / 2 : ℝ) * (S.card : ℝ) ≤ ∑ k : Fin n_len, ∑ z1, pZ1 z1 * |rowSum z1 k| :=
      calc (1 / 2 : ℝ) * (S.card : ℝ) = ∑ _k ∈ S, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ k ∈ S, ∑ z1, pZ1 z1 * |rowSum z1 k| := Finset.sum_le_sum hhalf
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
            Finset.sum_nonneg (fun _ _ => mul_nonneg (hpZ1.1 _) (abs_nonneg _)))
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
          (fun s => (ptP0 P π_op3 (1 + s.1) 0).symm)).gens z k)).card : ℝ) ≤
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
    have hiff : ∀ k : Fin n_len, ((π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k)) ↔
        (π_op0 v 1 ((π_op0 u 0).symm k) ≠ (π_op0 w 0).symm k) := fun k => by
      constructor <;> intro h h0
      · apply h; rw [← h0, Equiv.symm_apply_apply]
      · apply h; exact congrArg (π_op0 v 1) h0 |>.trans (Equiv.apply_symm_apply _ _)
    have hrew : (Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k))) =
        Finset.univ.filter (fun k : Fin n_len =>
          π_op0 (opRelList T)[⟨idx, hidx.1⟩].2.1 1
            ((π_op0 (opRelList T)[⟨idx, hidx.1⟩].1 0).symm k) ≠
            (π_op0 (opRelList T)[⟨idx, hidx.1⟩].2.2 0).symm k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      have heq := hidx.2; rw [Fin.getElem_fin, heq]
    rw [hrew]; exact h1
  have hid_u : ∀ u < totalOps T, ((Finset.univ.filter (fun k : Fin n_len =>
      (π_op0 u 0).symm k ≠ (π_op0 u 1).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν := by
    intro u hu
    have hmem : (u, u, 0) ∈ opRelList T := by
      unfold opRelList opRelListRep
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨u, hu, rfl⟩)
    have h1 := hmem_opRel u u 0 hmem
    have h0 : (π_op0 0 0).symm = 1 := by simp [π_op0, ptP0]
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
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun k _ => by simp))
      rw [hcard0, Nat.cast_zero]; positivity
    · have hz_nz : z ≠ 0 := fun h => h0 (Or.inl h)
      have hle_g : z.natAbs ≤ T.numGens := Nat.le_of_not_lt (fun h => h0 (Or.inr h))
      let s : ℕ := z.natAbs - 1
      have hs : s < T.numGens := by omega
      by_cases hpos : 0 < z
      · have hl : letterNameIdx T.numGens z = 1 + s := by
          unfold letterNameIdx letterNameIdxRep; cases z with
          | ofNat n =>
            have hn0 : n ≠ 0 := by omega
            have hle' : n ≤ T.numGens := by omega
            simp only [intToIntRep, hn0, hle', ↓reduceIte]; rfl
          | negSucc n => exact False.elim (not_lt.mpr (Int.negSucc_lt_zero n).le hpos)
        have he : evalLetter M_fin.gens z = M_fin.gens ⟨s, hs⟩ := by
          unfold evalLetter; simp only [hz_nz, hle_g, hpos, ↓reduceDIte, ↓reduceIte]; rfl
        rw [hl, he]; dsimp [M_fin]
        have h1 := hid_u (1 + s) (by unfold totalOps totalOpsData; omega)
        have hiff : ∀ k, ((π_op0 (1 + s) 1).symm k ≠ (π_op0 (1 + s) 0).symm k) ↔
            ((π_op0 (1 + s) 0).symm k ≠ (π_op0 (1 + s) 1).symm k) := fun k => ne_comm
        simp_rw [hiff]; exact le_trans h1 (by nlinarith)
      · have hneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hz_nz
        have hl : letterNameIdx T.numGens z = 1 + T.numGens + s := by
          unfold letterNameIdx letterNameIdxRep; cases z with
          | ofNat n => exact False.elim (by change (n : ℤ) < 0 at hneg; omega)
          | negSucc n =>
            have hle' : n + 1 ≤ T.numGens := by dsimp [s] at hs; omega
            simp only [intToIntRep, Bool.true_eq_false, hle', ↓reduceIte]; rfl
        have he : evalLetter M_fin.gens z = (M_fin.gens ⟨s, hs⟩).symm := by
          unfold evalLetter; simp only [hz_nz, hle_g, hpos, ↓reduceDIte, ↓reduceIte]; rfl
        rw [hl, he]; dsimp [M_fin]; simp only [inv_inv]
        have hinv_mem : (0, 1 + T.numGens + s, 1 + s) ∈ opRelList T := by
          unfold opRelList opRelListRep
          simp only [List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inl (Or.inr ⟨s, hs, Or.inr rfl⟩)
        have h_inv_step : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm k) ≠ k)).card : ℝ) ≤
            4 * (n_len : ℝ) * ν := by
          have h0 := hmem_opRel 0 (1 + T.numGens + s) (1 + s) hinv_mem
          have h0_id : (π_op0 0 0).symm = 1 := by simp [π_op0, ptP0]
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
        exact le_trans h_swap_step (by nlinarith)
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
          (fun s => (ptP0 P π_op3 (1 + s.1) 0).symm)).gens z k)).card : ℝ) ≤
      12 * (n_len : ℝ) * ν) :
    ∀ r : Fin T.words.length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        (ptP0 P π_op3 (wordNameIdx T r.1) 0).symm k ≠
          evalWord (FinitePermModel.mk n_len hn_pos
            (fun s => (ptP0 P π_op3 (1 + s.1) 0).symm)).gens T.words[r] k)).card : ℝ) ≤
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
          simp [hget]
        have hπ00 : π_op0 0 0 = 1 := by simp [π_op0, ptP0]
        rw [hs0, hπ00]
        have hcard0 : (Finset.univ.filter (fun k : Fin n_len =>
            (1 : Equiv.Perm (Fin n_len)).symm k ≠ k)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun k _ => by simp))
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
          simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.length_map]
          refine Or.inr ⟨r.1, r.2, p, by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]
            simpa using hp_lt, ?_⟩
          have hw : ((T.words.map (List.map intToIntRep)).getD r.1 []).getD p (false, 0) =
              intToIntRep T.words[r][p] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]
            simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp_lt]
          have hlen_eq : (T.words.map (List.map intToIntRep)).map List.length =
              T.words.map List.length := by
            rw [List.map_map]; exact List.map_congr_left (fun _ _ => List.length_map _)
          rw [hw, hlen_eq]; rfl
        have h_rel := hmem_opRel _ _ _ hstep_mem
        have h_let := hletter_dis T.words[r][p]
        have h_ih := ih (by omega)
        have hp1_eq : T.words[r].length - d = p + 1 := by dsimp [p]; omega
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
        have hcast : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop p) k)).card : ℝ) ≤
            (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by exact_mod_cast (by omega)
        push_cast
        rw [show 16 * ((d : ℝ) + 1) * (n_len : ℝ) * ν =
          4 * (n_len : ℝ) * ν + 12 * (n_len : ℝ) * ν + 16 * (d : ℝ) * (n_len : ℝ) * ν by ring]
        linarith
    have h0 := hsuff T.words[r].length le_rfl
    simpa [wordNameIdx] using h0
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
      rw [← h4 rf]
      cases hcb : colorMatchBit (j_i k) r
      · rw [decide_eq_false_iff_not]; intro hfix; apply h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rm, hfix, hcb⟩
      · rw [decide_eq_true_eq]; by_contra hne; apply h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rm, hcb, fun heq => hne ?_⟩
        rw [← heq, Equiv.symm_apply_apply]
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
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) :=
              by
      exact_mod_cast hcard_nat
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
                linarith
        _ ≤ (2 + ∑ _r : Fin T.words.length, (14 : ℝ)) * (n_len : ℝ) * ν +
              (∑ r : Fin T.words.length, 16 * (T.words[r].length : ℝ)) * (n_len : ℝ) * ν := by
              simp_rw [← Finset.sum_mul]; linarith [h14]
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
        (n_len : ℝ) - (BadVerts.card : ℝ) := by exact_mod_cast (by omega)
    push_cast; rw [hcast]; field_simp [hn_posR.ne']; ring
  have hdiv_le : (BadVerts.card : ℝ) / (n_len : ℝ) ≤
      (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) * ν := by
    rw [div_le_iff₀ hn_posR]; exact le_trans hBad_card (le_of_eq (by ring))
  exact ⟨M_fin, by rw [h1m]; exact hdiv_le⟩

end RigidityRepairAndStep4

end UMT2
