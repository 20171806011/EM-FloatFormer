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
# UMT-2 Chapter 4 Part 4B1: Q-Role Mask Variance & Lift
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section QRoleMaskVar

lemma permTestDeltaL_props (P : CompilerParams) (ℓ : Fin P.lSig) :
    0 < permTestDeltaL P ℓ ∧
    (P.q : ℝ) * permTestDeltaL P ℓ < 1 / 512 ∧
    (P.aSig ℓ.1 : ℝ) * permTestDeltaL P ℓ =
      ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e ∧
    permTestDeltaL P ℓ =
      ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hsig := permTest_gibbs_sig_prop P
  let e0 : Fin P.q := ⟨0, hq⟩
  have hZ_eq : gibbsSigZ P ℓ =
      ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
    unfold gibbsSigZ gibbsSigCost
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))))
      (Finset.mem_univ e0)
    have he0 : (2 : ℝ) ^ (-(if e0.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) = 1 := by simp [e0]
    have hrest : ∑ e ∈ Finset.univ.erase e0,
        (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
        ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
      have hconst : ∀ e ∈ Finset.univ.erase e0,
          (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
            1 / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := fun e he => by
        have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
        simp only [hne, ↓reduceIte, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
        push_cast; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ e0), Finset.card_fin, nsmul_eq_mul, mul_one_div]
    rw [← hsplit, he0, hrest]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
        ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ P.q)]
      push_cast; rfl
    rw [hcast]; field [h2pos.ne']
  have hnum_pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
    have hq32 := P.q_ge_32
    exact_mod_cast Nat.sub_pos_of_lt
      (lt_of_lt_of_le (by omega : 1 < P.q) (Nat.le_add_left P.q _))
  have hZ_pos : 0 < gibbsSigZ P ℓ := by rw [hZ_eq]; exact div_pos hnum_pos (by positivity)
  have hdelta_eq : permTestDeltaL P ℓ =
      ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
    have hperm0 : permTestDeltaL P ℓ = 1 - gibbsSigProb P ℓ e0 := rfl
    have h0_prob : gibbsSigProb P ℓ e0 = 1 / gibbsSigZ P ℓ := by
      unfold gibbsSigProb gibbsSigCost; simp [e0]
    rw [hperm0, h0_prob, hZ_eq]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
        ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ P.q)]
      push_cast; rfl
    have hnum_pos' : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) :=
      hcast ▸ hnum_pos
    rw [hcast]; field [hnum_pos'.ne', h2pos.ne']
  have hdelta_pos : 0 < permTestDeltaL P ℓ := by
    rw [hdelta_eq]
    have hqm1 : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by
      have := P.q_ge_32; exact_mod_cast (by omega : 0 < P.q - 1)
    exact div_pos hqm1 hnum_pos
  have ha_ge : 64 * P.q ≤ P.aSig ℓ.1 := by
    unfold CompilerParams.aSig CompilerParams.wSig
    have h1 : 1 ≤ 2 ^ ℓ.1 := Nat.one_le_two_pow
    nlinarith
  have hpow_ge : P.q * (P.q - 1) * 512 < 2 ^ P.aSig ℓ.1 + P.q - 1 := by
    have ha32 : 32 ≤ P.aSig ℓ.1 := by omega
    have hcube : ∀ n : ℕ, 32 ≤ n → n ^ 3 ≤ 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hm2 : 32 * m ≤ m ^ 2 := by nlinarith
        have hm3 : 32 * m ^ 2 ≤ m ^ 3 := by
          calc 32 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
            _ = m ^ 3 := by ring
        calc (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
          _ ≤ 2 * m ^ 3 := by nlinarith
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    have h1 : P.q * (P.q - 1) * 512 < P.aSig ℓ.1 ^ 3 := by
      have hq32 := P.q_ge_32
      have hq1 : P.q * (P.q - 1) ≤ P.q * P.q := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have ha2 : 64 * 64 * (P.q * P.q) ≤ P.aSig ℓ.1 ^ 2 := by nlinarith
      have ha3 : 64 * 64 * 64 * (P.q * P.q) ≤ P.aSig ℓ.1 ^ 3 := by
        calc 64 * 64 * 64 * (P.q * P.q) = 64 * (64 * 64 * (P.q * P.q)) := by ring
          _ ≤ (64 * P.q) * P.aSig ℓ.1 ^ 2 := Nat.mul_le_mul (by omega) ha2
          _ ≤ P.aSig ℓ.1 * P.aSig ℓ.1 ^ 2 := Nat.mul_le_mul_right _ ha_ge
          _ = P.aSig ℓ.1 ^ 3 := by ring
      nlinarith
    have h2 := hcube (P.aSig ℓ.1) ha32
    omega
  have hq_delta : (P.q : ℝ) * permTestDeltaL P ℓ < 1 / 512 := by
    rw [hdelta_eq, mul_div_assoc', div_lt_iff₀ hnum_pos]
    have hcast : ((P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ)) * 512 <
        ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      exact_mod_cast hpow_ge
    linarith
  have ha_delta : (P.aSig ℓ.1 : ℝ) * permTestDeltaL P ℓ =
      ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) (Finset.mem_univ e0)
    have he0 : gibbsSigProb P ℓ e0 * gibbsSigCost P ℓ e0 = 0 := by simp [gibbsSigCost, e0]
    have h1 : permTestDeltaL P ℓ = ∑ e ∈ Finset.univ.erase e0, gibbsSigProb P ℓ e := by
      have hsum1 : gibbsSigProb P ℓ e0 +
          ∑ e ∈ Finset.univ.erase e0, gibbsSigProb P ℓ e = 1 :=
        (Finset.add_sum_erase Finset.univ (gibbsSigProb P ℓ) (Finset.mem_univ e0)).trans
          (hsig.1 ℓ).1.2
      have hperm0 : permTestDeltaL P ℓ = 1 - gibbsSigProb P ℓ e0 := rfl
      linarith [hperm0, hsum1]
    rw [h1, Finset.mul_sum, ← hsplit, he0, zero_add]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
    unfold gibbsSigCost; simp only [hne, ↓reduceIte]; ring
  exact ⟨hdelta_pos, hq_delta, ha_delta, hdelta_eq⟩

private lemma fin_add_ne_self {q : ℕ} (a b : Fin q) (hb : b.1 ≠ 0) : a + b ≠ a := by
  intro h
  have ha := a.2; have hb2 := b.2
  have hm : (a.1 + b.1) % q = a.1 := by simpa [Fin.val_add] using congrArg Fin.val h
  by_cases hlt : a.1 + b.1 < q
  · rw [Nat.mod_eq_of_lt hlt] at hm; exact hb (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    exact hb (by omega)

private lemma fin_add_left_cancel {q : ℕ} (a b c : Fin q) (h : a + b = a + c) : b = c := by
  have ha := a.2; have hb := b.2; have hc := c.2
  have hm : (a.1 + b.1) % q = (a.1 + c.1) % q := by
    simpa [Fin.val_add] using congrArg Fin.val h
  apply Fin.ext
  by_cases hltb : a.1 + b.1 < q <;> by_cases hltc : a.1 + c.1 < q
  · rw [Nat.mod_eq_of_lt hltb, Nat.mod_eq_of_lt hltc] at hm; omega
  · rw [Nat.mod_eq_of_lt hltb, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hltc] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega

private lemma fin_add_diff_eq {q : ℕ} (hq : 0 < q) (a x : Fin q) :
    a + ⟨(x.1 + (q - a.1)) % q, Nat.mod_lt _ hq⟩ = x := by
  have ha := a.2; have hx := x.2
  apply Fin.ext
  rw [Fin.val_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show a.1 + (x.1 + (q - a.1)) = q + x.1 by omega, Nat.add_mod, Nat.mod_self,
    zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hx]

private lemma fin_diff_ne_zero {q : ℕ} (_hq : 0 < q) (a x : Fin q) (hne : a ≠ x) :
    (x.1 + (q - a.1)) % q ≠ 0 := by
  intro hm
  have ha := a.2; have hx := x.2
  have hne_v : a.1 ≠ x.1 := fun h => hne (Fin.ext h)
  by_cases hlt : x.1 + (q - a.1) < q
  · rw [Nat.mod_eq_of_lt hlt] at hm; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega

/-- Disjoint-error outcome type for a single `q`-role signal field: `none` = zero errors,
    `some (r, alt)` = only role `r` errs with nonzero shift `alt`. -/
abbrev DisjointErrIdx (q : ℕ) : Type :=
  Option (Fin q × { a : Fin q // a.1 ≠ 0 })

def applyDisjointErr {q : ℕ} (c : Fin q → Fin q) (idx : DisjointErrIdx q) : Fin q → Fin q :=
  match idx with
  | none => c
  | some (r, alt) => fun r' => if r' = r then c r + alt.1 else c r'

noncomputable def disjointErrSigDist (P : CompilerParams) (ℓ : Fin P.lSig) :
    DisjointErrIdx P.q → ℝ
  | none => 1 - (P.q : ℝ) * permTestDeltaL P ℓ
  | some _ => permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)

lemma disjointErrSigDist_props (P : CompilerParams) (ℓ : Fin P.lSig) :
    IsProbDist (disjointErrSigDist P ℓ) ∧
    (∀ (c : Fin P.q → Fin P.q) (r : Fin P.q) (x : Fin P.q),
      (∑ idx : DisjointErrIdx P.q,
        if applyDisjointErr c idx r = x then disjointErrSigDist P ℓ idx else 0) =
      gibbsSigCenterProb P ℓ (c r) x) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqm1_pos : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by
    have := P.q_ge_32; exact_mod_cast (by omega : 0 < P.q - 1)
  have hdp := permTestDeltaL_props P ℓ
  have hcard_alt : Fintype.card { a : Fin P.q // a.1 ≠ 0 } = P.q - 1 := by
    have h1 : Fintype.card { a : Fin P.q // a.1 ≠ 0 } =
        (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)).card := Fintype.card_subtype _
    have h2 : (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)) =
        Finset.univ.erase ⟨0, hq⟩ := by
      ext a; simp [Fin.ext_iff]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hprob : IsProbDist (disjointErrSigDist P ℓ) := by
    refine ⟨fun idx => ?_, ?_⟩
    · cases idx with
      | none => dsimp [disjointErrSigDist]; linarith [hdp.2.1]
      | some _ => exact div_nonneg hdp.1.le hqm1_pos.le
    · rw [Fintype.sum_option]
      dsimp [disjointErrSigDist]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, hcard_alt, Fintype.card_fin, nsmul_eq_mul]
      field [hqm1_pos.ne']
  refine ⟨hprob, fun c r x => ?_⟩
  rw [Fintype.sum_option]
  have hsome_split : (∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
      if applyDisjointErr c (some p) r = x then disjointErrSigDist P ℓ (some p) else 0) =
      (∑ p : { a : Fin P.q // a.1 ≠ 0 },
        if c r + p.1 = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) +
      (∑ r' ∈ Finset.univ.erase r, ∑ _p : { a : Fin P.q // a.1 ≠ 0 },
        if c r = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) := by
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      simp [applyDisjointErr, disjointErrSigDist]
    · refine Finset.sum_congr rfl (fun r' hr' => Finset.sum_congr rfl (fun p _ => ?_))
      have hne : r ≠ r' := (Finset.mem_erase.mp hr').1.symm
      simp [applyDisjointErr, disjointErrSigDist, hne]
  have hother_r : (∑ _r' ∈ Finset.univ.erase r, ∑ _p : { a : Fin P.q // a.1 ≠ 0 },
      if c r = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) =
      if c r = x then ((P.q - 1 : ℕ) : ℝ) * permTestDeltaL P ℓ else 0 := by
    simp_rw [Finset.sum_const, Finset.card_univ, hcard_alt, nsmul_eq_mul]
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    split_ifs
    · field [hqm1_pos.ne']
    · simp
  have hsig_prop := permTest_gibbs_sig_prop P
  have hZ_pos : 0 < gibbsSigZ P ℓ := by
    unfold gibbsSigZ
    exact Finset.sum_pos (fun _ _ => by positivity) (fin_univ_nonempty hq)
  by_cases hx : c r = x
  · subst hx
    have hnone : (if applyDisjointErr c none r = c r then disjointErrSigDist P ℓ none else 0) =
        1 - (P.q : ℝ) * permTestDeltaL P ℓ := by simp [applyDisjointErr, disjointErrSigDist]
    have hr_zero : (∑ p : { a : Fin P.q // a.1 ≠ 0 },
        if c r + p.1 = c r then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      have hne : c r + p.1 ≠ c r := fin_add_ne_self (c r) p.1 p.2
      simp [hne]
    rw [hsome_split, hnone, hr_zero, zero_add, hother_r]
    simp only [↓reduceIte]
    have hsum_val : (1 - (P.q : ℝ) * permTestDeltaL P ℓ) +
        ((P.q - 1 : ℕ) : ℝ) * permTestDeltaL P ℓ = 1 - permTestDeltaL P ℓ := by
      have hqm1_eq : ((P.q - 1 : ℕ) : ℝ) = (P.q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
      rw [hqm1_eq]; ring
    rw [hsum_val]
    have hg0 : gibbsSigCenterProb P ℓ (c r) (c r) = gibbsSigProb P ℓ ⟨0, hq⟩ := by
      unfold gibbsSigCenterProb gibbsSigProb gibbsSigCost; simp
    rw [hg0]
    unfold permTestDeltaL; ring
  · have hnone : (if applyDisjointErr c none r = x then disjointErrSigDist P ℓ none else 0) =
        0 := by
      simp [applyDisjointErr, hx]
    have hdiff_ne : (x.1 + (P.q - (c r).1)) % P.q ≠ 0 := fin_diff_ne_zero hq (c r) x hx
    let aStar : { a : Fin P.q // a.1 ≠ 0 } :=
      ⟨⟨(x.1 + (P.q - (c r).1)) % P.q, Nat.mod_lt _ hq⟩, hdiff_ne⟩
    have hr_one : (∑ p : { a : Fin P.q // a.1 ≠ 0 },
        if c r + p.1 = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) =
        permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single aStar]
      · have hmatch : c r + aStar.1 = x := fin_add_diff_eq hq (c r) x
        simp [hmatch]
      · intro p _ hpne
        have hne : c r + p.1 ≠ x := fun h => hpne (Subtype.ext
          (fin_add_left_cancel (c r) p.1 aStar.1 (h.trans (fin_add_diff_eq hq (c r) x).symm)))
        simp [hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [hsome_split, hnone, zero_add, hr_one, hother_r]
    simp only [hx, ↓reduceIte, add_zero]
    rw [hdp.2.2.2]
    have hnum_pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      have hq32 := P.q_ge_32
      exact_mod_cast Nat.sub_pos_of_lt
        (lt_of_lt_of_le (by omega : 1 < P.q) (Nat.le_add_left P.q _))
    have hdiv_eq : (((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ)) /
        ((P.q - 1 : ℕ) : ℝ) = 1 / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      field [hqm1_pos.ne', hnum_pos.ne']
    rw [hdiv_eq]
    unfold gibbsSigCenterProb
    have hne' : x ≠ c r := Ne.symm hx
    simp only [hne', ↓reduceIte]
    have hZ_eq : gibbsSigZ P ℓ =
        ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
      have h1 : permTestDeltaL P ℓ = 1 - 1 / gibbsSigZ P ℓ := by
        have hperm0 : permTestDeltaL P ℓ = 1 - gibbsSigProb P ℓ ⟨0, hq⟩ := rfl
        have h0_prob : gibbsSigProb P ℓ ⟨0, hq⟩ = 1 / gibbsSigZ P ℓ := by
          unfold gibbsSigProb gibbsSigCost; simp
        rw [hperm0, h0_prob]
      have heq_rec : 1 - 1 / gibbsSigZ P ℓ =
          ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := h1 ▸ hdp.2.2.2
      have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
      have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
          ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
        rw [Nat.add_sub_assoc (by omega : 1 ≤ P.q)]
        push_cast; rfl
      have hZ_clear : (gibbsSigZ P ℓ - 1) * ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
          ((P.q - 1 : ℕ) : ℝ) * gibbsSigZ P ℓ := by
        have hmul := congrArg
          (· * (gibbsSigZ P ℓ * ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ))) heq_rec
        have hl : (1 - 1 / gibbsSigZ P ℓ) *
            (gibbsSigZ P ℓ * ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ)) =
            (gibbsSigZ P ℓ - 1) * ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
          field [hZ_pos.ne']
        have hr : ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) *
            (gibbsSigZ P ℓ * ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ)) =
            ((P.q - 1 : ℕ) : ℝ) * gibbsSigZ P ℓ := by
          field [hnum_pos.ne']
        linarith [hmul, hl, hr]
      rw [eq_div_iff h2pos.ne', hcast]
      rw [hcast] at hZ_clear
      nlinarith
    rw [hZ_eq, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    push_cast
    field [h2pos.ne', hnum_pos.ne']

private lemma compilerParams_q_le_B (P : CompilerParams) : P.q ≤ P.B := by
  have h1 : P.q = 2 ^ P.kPow := rfl
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hSa_ge : P.aSig 0 ≤ P.Sa := by
    unfold CompilerParams.Sa
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr P.lSig_pos)
  have ha0 : P.aSig 0 = 64 * P.q := by
    unfold CompilerParams.aSig CompilerParams.wSig; simp
  have hB : P.B = 100 * (P.Sa + P.K + 1) := rfl
  omega

lemma compilerParams_q_le_T_tag (P : CompilerParams) : P.q ≤ P.T_tag := by
  have h1 : P.q = 2 ^ P.kPow := rfl
  have h2 : P.kPow < P.q := Nat.lt_pow_self (by norm_num : 1 < 2)
  have h3 : P.q ≤ P.B := compilerParams_q_le_B P
  have h4 : P.kPow ≤ 16 * (P.B + 1) := by omega
  unfold CompilerParams.T_tag
  exact le_trans (by rw [h1]) (Nat.pow_le_pow_right (by norm_num) h4)

private lemma distinctTagDist_props (P : CompilerParams) :
    let _hT_ge_q : P.q ≤ P.T_tag := compilerParams_q_le_T_tag P
    Nonempty (Fin P.q ↪ Fin P.T_tag) ∧
    (0 < Fintype.card (Fin P.q ↪ Fin P.T_tag)) ∧
    let pTag : (Fin P.q ↪ Fin P.T_tag) → ℝ := fun _ =>
      1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)
    IsProbDist pTag ∧
    (∀ (r : Fin P.q) (t : Fin P.T_tag),
      (∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t then pTag f else 0) = 1 / (P.T_tag : ℝ)) := by
  classical
  have hT_ge_q : P.q ≤ P.T_tag := compilerParams_q_le_T_tag P
  let f0 : Fin P.q ↪ Fin P.T_tag :=
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hT_ge_q⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hne : Nonempty (Fin P.q ↪ Fin P.T_tag) := ⟨f0⟩
  have hcard_pos : 0 < Fintype.card (Fin P.q ↪ Fin P.T_tag) := Fintype.card_pos_iff.mpr hne
  have hcard_posR : (0 : ℝ) < (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  let pTag : (Fin P.q ↪ Fin P.T_tag) → ℝ := fun _ =>
    1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)
  have hpTag : IsProbDist pTag := ⟨fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hcard_posR.ne']⟩
  refine ⟨hne, hcard_pos, hpTag, fun r t => ?_⟩
  have hconst : ∀ t₁ t₂ : Fin P.T_tag,
      (∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t₁ then pTag f else 0) =
      (∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t₂ then pTag f else 0) := by
    intro t₁ t₂
    let eSwap : (Fin P.q ↪ Fin P.T_tag) ≃ (Fin P.q ↪ Fin P.T_tag) :=
      { toFun := fun f => f.trans (Equiv.swap t₁ t₂).toEmbedding
        invFun := fun f => f.trans (Equiv.swap t₁ t₂).toEmbedding
        left_inv := fun f => by ext x; simp
        right_inv := fun f => by ext x; simp }
    refine (Fintype.sum_equiv eSwap
      (fun f => if f r = t₁ then pTag f else 0)
      (fun f => if f r = t₂ then pTag f else 0)
      (fun f => ?_))
    have heq : (f r = t₁) ↔ (eSwap f r = t₂) := by
      simp [eSwap, Equiv.swap_apply_eq_iff]
    dsimp [pTag]; simp only [heq]
  have hsum_all : (∑ t' : Fin P.T_tag, ∑ f : Fin P.q ↪ Fin P.T_tag,
      if f r = t' then pTag f else 0) = 1 := by
    rw [Finset.sum_comm]
    have hpt : ∀ f : Fin P.q ↪ Fin P.T_tag,
        (∑ t' : Fin P.T_tag, if f r = t' then pTag f else 0) = pTag f := fun f => by
      simp
    simp_rw [hpt]
    exact hpTag.2
  have hconst_sum : (∑ t' : Fin P.T_tag, ∑ f : Fin P.q ↪ Fin P.T_tag,
      if f r = t' then pTag f else 0) =
      (P.T_tag : ℝ) * ∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t then pTag f else 0 := by
    rw [Finset.sum_congr rfl (fun t' _ => hconst t' t), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  rw [hconst_sum] at hsum_all
  exact eq_one_div_of_mul_eq_one_right hsum_all

lemma perm_two_coord_offdiag {q : ℕ} (hq : 2 ≤ q) (r0 r1 : Fin q) (hne : r0 ≠ r1) :
    ∀ x x' : Fin q,
      (∑ π : Equiv.Perm (Fin q),
        if π r0 = x ∧ π r1 = x' then 1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
      if x' ≠ x then 1 / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) else 0 := by
  classical
  intro x x'
  have hq_pos : 0 < q := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)
  by_cases hxx' : x' = x
  · subst hxx'
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    refine Finset.sum_eq_zero (fun π _ => ?_)
    have hno : ¬ (π r0 = x' ∧ π r1 = x') := fun h => hne (π.injective (h.1.trans h.2.symm))
    simp [hno]
  · have hite : (if x' ≠ x then 1 / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) else 0) =
        1 / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) := by simp [hxx']
    rw [hite]
    have hconst : ∀ y y' : Fin q, y' ≠ y →
        (∑ π : Equiv.Perm (Fin q), if π r0 = y ∧ π r1 = y' then (1 : ℝ) else 0) =
        (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) := by
      intro y y' hyy'
      obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin q), σ y = x ∧ σ y' = x' := by
        let σ₁ := Equiv.swap y x
        let σ₂ := Equiv.swap (σ₁ y') x'
        have h_neq : σ₁ y' ≠ x := fun h => hyy' (σ₁.injective (h.trans (Equiv.swap_apply_left y
            x).symm))
        refine ⟨σ₁.trans σ₂, ?_, ?_⟩
        · dsimp [σ₁, σ₂]; rw [Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h_neq.symm (fun h => hxx' h.symm)]
        · simp [σ₂, Equiv.swap_apply_left]
      let ePerm : Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin q) :=
        { toFun := fun π => π.trans σ
          invFun := fun π => π.trans σ.symm
          left_inv := fun π => by ext z; simp
          right_inv := fun π => by ext z; simp }
      exact Fintype.sum_equiv ePerm
        (fun π => if π r0 = y ∧ π r1 = y' then (1 : ℝ) else 0)
        (fun π => if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0)
        (fun π => by
          have heq : (π r0 = y ∧ π r1 = y') ↔ (ePerm π r0 = x ∧ ePerm π r1 = x') := by
            dsimp [ePerm]; rw [← hσ0, ← hσ1]
            exact ⟨fun h => ⟨congrArg σ h.1, congrArg σ h.2⟩,
              fun h => ⟨σ.injective h.1, σ.injective h.2⟩⟩
          simp only [heq])
    have hsum_all : (∑ yy' : Fin q × Fin q, if yy'.2 ≠ yy'.1 then
        (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
        (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
      have hswap : (∑ π : Equiv.Perm (Fin q), ∑ yy' : Fin q × Fin q,
          if yy'.2 ≠ yy'.1 then (if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
          ∑ π : Equiv.Perm (Fin q), (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun π _ => ?_)
        have hne_π : π r1 ≠ π r0 := π.injective.ne hne.symm
        rw [Finset.sum_eq_single (π r0, π r1)]
        · simp [hne_π]
        · intro yy' _ hneq
          by_cases hcond : yy'.2 ≠ yy'.1
          · have hno : ¬ (π r0 = yy'.1 ∧ π r1 = yy'.2) :=
              fun h => hneq (Prod.ext h.1.symm h.2.symm)
            simp [hcond, hno]
          · simp [hcond]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hpt : (∑ yy' : Fin q × Fin q, if yy'.2 ≠ yy'.1 then
          (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
          ∑ π : Equiv.Perm (Fin q), ∑ yy' : Fin q × Fin q,
            if yy'.2 ≠ yy'.1 then (if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0 := by
        have hite_sum : ∀ yy' : Fin q × Fin q,
            (if yy'.2 ≠ yy'.1 then (∑ π : Equiv.Perm (Fin q),
              if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
            ∑ π : Equiv.Perm (Fin q), if yy'.2 ≠ yy'.1 then
              (if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0 := by
          intro yy'; split_ifs <;> simp
        simp_rw [hite_sum]
        exact Finset.sum_comm
      rw [hpt, hswap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcount_off : (∑ yy' : Fin q × Fin q, if yy'.2 ≠ yy'.1 then
        (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
        ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) *
          (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) := by
      have hpt : ∀ yy' : Fin q × Fin q, (if yy'.2 ≠ yy'.1 then
          (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
          (if yy'.2 ≠ yy'.1 then (1 : ℝ) else 0) *
            (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) := fun yy' => by
        by_cases h : yy'.2 ≠ yy'.1
        · simp [h, hconst yy'.1 yy'.2 h]
        · simp [h]
      rw [Finset.sum_congr rfl (fun yy' _ => hpt yy'), ← Finset.sum_mul]
      congr 1
      rw [Fintype.sum_prod_type]
      have hinner : ∀ y : Fin q, (∑ y' : Fin q, if y' ≠ y then (1 : ℝ) else 0) = ((q -
          1 : ℕ) : ℝ) :=
        fun y => by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun y' : Fin q => y' ≠ y) = Finset.univ.erase y := by
            ext z; simp
          rw [hf, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_fin,
            nsmul_eq_mul, mul_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hq_posR : (0 : ℝ) < (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      exact mul_pos h1 h2
    have hrew : (∑ π : Equiv.Perm (Fin q),
        if π r0 = x ∧ π r1 = x' then 1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
        (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) /
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
      rw [finset_sum_div]
      refine Finset.sum_congr rfl (fun π _ => by split_ifs <;> simp)
    rw [hrew, div_eq_div_iff hcard_pos.ne' hq_posR.ne', one_mul, mul_comm]
    linarith [hsum_all, hcount_off]

private lemma V_empQ_pure_aux {q : ℕ} (hq : 32 ≤ q) (vals : Fin q → Fin q) :
    let hq0 : 0 < q := by omega
    isPureTuple q hq0 vals = true → V_empQ q vals = 0 ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 0 := by
  intro hq0 hp
  have hqR : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq0
  have hq32R : (32 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hconst : ∀ r : Fin q, vals r = vals ⟨0, hq0⟩ := by
    unfold isPureTuple at hp; exact of_decide_eq_true hp
  let c0 := vals ⟨0, hq0⟩
  have hcnt0 : empiricalCounts q vals c0 = q := by
    unfold empiricalCounts
    have hf : Finset.univ.filter (fun t : Fin q => vals t = c0) = Finset.univ := by
      ext t; simp [hconst t, c0]
    rw [hf, Finset.card_univ, Fintype.card_fin]
  have hcnt_other : ∀ x : Fin q, x ≠ c0 → empiricalCounts q vals x = 0 := fun x hx => by
    unfold empiricalCounts
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _; simp [hconst t, c0, hx.symm]
  have hmaxC : Finset.univ.sup (empiricalCounts q vals) = q := by
    apply le_antisymm
    · refine Finset.sup_le (fun x _ => ?_)
      by_cases hx : x = c0
      · rw [hx, hcnt0]
      · rw [hcnt_other x hx]; exact Nat.zero_le _
    · exact le_trans (le_of_eq hcnt0.symm) (Finset.le_sup (Finset.mem_univ c0))
  have hdU : dU_empQ q vals = ((q - 1 : ℕ) : ℚ) / (q : ℚ) := by
    unfold dU_empQ
    have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) = 2 * (q - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0), hcnt0]
      have he1 : Int.natAbs ((q : ℤ) - 1) = q - 1 := by omega
      have he2 : ∑ x ∈ Finset.univ.erase c0, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) =
          q - 1 := by
        have hpt : ∀ x ∈ Finset.univ.erase c0,
            Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) = 1 := fun x hx => by
          rw [hcnt_other x (Finset.mem_erase.mp hx).1]; norm_num
        rw [Finset.sum_congr rfl hpt, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_fin, smul_eq_mul, mul_one]
      omega
    rw [hsum]; push_cast; field [hqR.ne']
  have hdU_cast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
  have hV : V_empQ q vals = 0 := by
    unfold V_empQ; rw [hmaxC, hdU, hdU_cast]; dsimp only
    have h1 : 1 - (q : ℚ) / (q : ℚ) = 0 := by field [hqR.ne']
    have h2 : 0 ≤ ((q : ℚ) - 1) / (q : ℚ) - 1 / (q : ℚ) := by
      rw [← sub_div]; exact div_nonneg (by linarith) hqR.le
    rw [h1, min_eq_left h2]
  have hnear : isNearPrototypeQ q vals = true := by
    unfold isNearPrototypeQ; rw [hmaxC]; simp
  have hF : F_empQ q vals = 0 := by
    unfold F_empQ; rw [hdU, hdU_cast]
    have hneg : 2 - 4 * (((q : ℚ) - 1) / (q : ℚ)) ≤ 0 := by
      rw [div_eq_mul_inv]; nlinarith [inv_mul_cancel₀ hqR.ne']
    rw [max_eq_left hneg, min_eq_right zero_le_one]
  exact ⟨hV, hnear, hF⟩

private lemma V_empQ_latin_aux {q : ℕ} (hq : 32 ≤ q) (vals : Fin q → Fin q) :
    isLatinTuple q vals = true → V_empQ q vals = -(1 : ℚ) / (q : ℚ) ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 1 := by
  intro hl
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq0
  have hsurj : ∀ x : Fin q, ∃ r : Fin q, vals r = x := by
    unfold isLatinTuple at hl; exact of_decide_eq_true hl
  have hbij : Function.Bijective vals := Finite.surjective_iff_bijective.mp hsurj
  have hcnt : ∀ x : Fin q, empiricalCounts q vals x = 1 := fun x => by
    obtain ⟨r, hr⟩ := hsurj x
    unfold empiricalCounts
    have hf : Finset.univ.filter (fun t : Fin q => vals t = x) = {r} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ht => hbij.1 (ht.trans hr.symm), fun ht => ht ▸ hr⟩
    rw [hf, Finset.card_singleton]
  have hmaxC : Finset.univ.sup (empiricalCounts q vals) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le (fun x _ => by rw [hcnt x])
    · let x0 : Fin q := ⟨0, hq0⟩
      exact le_trans (le_of_eq (hcnt x0).symm) (Finset.le_sup (Finset.mem_univ x0))
  have hdU : dU_empQ q vals = 0 := by
    unfold dU_empQ
    have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hcnt x]; norm_num)
    rw [hsum]; simp
  have hV : V_empQ q vals = -(1 : ℚ) / (q : ℚ) := by
    unfold V_empQ; rw [hmaxC, hdU, zero_sub, neg_div]
    have h1 : -((1 : ℚ) / (q : ℚ)) ≤ 1 - (1 : ℚ) / (q : ℚ) := by linarith
    exact min_eq_right h1
  have hnear : isNearPrototypeQ q vals = true := by
    unfold isNearPrototypeQ; rw [hdU]; simp [hqR.le]
  have hF : F_empQ q vals = 1 := by
    unfold F_empQ; rw [hdU]; norm_num
  exact ⟨hV, hnear, hF⟩

private lemma V_empQ_nonlatin_aux {q : ℕ} (hq : 32 ≤ q) (vals : Fin q → Fin q) :
    isLatinTuple q vals = false → 0 ≤ V_empQ q vals := by
  intro hnl
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq0
  have hnot : ¬ ∀ x : Fin q, ∃ r : Fin q, vals r = x := by
    intro h
    have ht : isLatinTuple q vals = true := decide_eq_true h
    rw [hnl] at ht; exact Bool.noConfusion ht
  have hex0 : ∃ x0 : Fin q, empiricalCounts q vals x0 = 0 := by
    by_contra hall
    apply hnot; intro x
    have hne0 : empiricalCounts q vals x ≠ 0 := fun h => hall ⟨x, h⟩
    unfold empiricalCounts at hne0
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    exact ⟨r, (Finset.mem_filter.mp hr).2⟩
  obtain ⟨x0, hx0⟩ := hex0
  have hex2 : ∃ x2 : Fin q, 2 ≤ empiricalCounts q vals x2 := by
    by_contra hlt
    have hle1 : ∀ x : Fin q, empiricalCounts q vals x ≤ 1 := fun x => by
      by_contra h; exact hlt ⟨x, by omega⟩
    have hsum_lt : ∑ x : Fin q, empiricalCounts q vals x < q := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0), hx0, zero_add]
      have hle : ∑ x ∈ Finset.univ.erase x0, empiricalCounts q vals x ≤ q - 1 := by
        calc
          _ ≤ ∑ _x ∈ Finset.univ.erase x0, 1 := Finset.sum_le_sum (fun x _ => hle1 x)
          _ = q - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ x0)]
      omega
    linarith [empiricalCounts_sum q vals]
  obtain ⟨x2, hx2⟩ := hex2
  have hmax_le_q : Finset.univ.sup (empiricalCounts q vals) ≤ q := by
    refine Finset.sup_le (fun x _ => ?_)
    have hle := empiricalCounts_sum q vals
    have := Finset.single_le_sum (f := empiricalCounts q vals) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
    linarith
  have hsum_abs_ge2 : 2 ≤ ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) := by
    have hne02 : x0 ≠ x2 := fun h => by rw [← h, hx0] at hx2; omega
    have hpair := Finset.add_sum_erase Finset.univ
      (fun x => Int.natAbs ((empiricalCounts q vals x : ℤ) - 1)) (Finset.mem_univ x0)
    have hmem2 : x2 ∈ Finset.univ.erase x0 := Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ _⟩
    have ht0 : Int.natAbs ((empiricalCounts q vals x0 : ℤ) - 1) = 1 := by rw [hx0]; norm_num
    have ht2 : 1 ≤ Int.natAbs ((empiricalCounts q vals x2 : ℤ) - 1) := by omega
    have hle2 := Finset.single_le_sum (f := fun x => Int.natAbs ((empiricalCounts q vals x : ℤ) -
        1))
      (fun _ _ => Nat.zero_le _) hmem2
    omega
  have hdU_ge : (1 : ℚ) / (q : ℚ) ≤ dU_empQ q vals := by
    unfold dU_empQ
    have hcast : (2 : ℚ) ≤ (∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) -
        1) : ℚ) := by
      exact_mod_cast hsum_abs_ge2
    rw [div_le_div_iff₀ hqR (by positivity : (0 : ℚ) < 2 * (q : ℚ))]
    push_cast; nlinarith
  have hmax_le_qR : ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast hmax_le_q
  unfold V_empQ
  exact le_min (sub_nonneg.mpr ((div_le_one hqR).mpr hmax_le_qR)) (sub_nonneg.mpr hdU_ge)

private lemma V_empQ_step_cnt_rel {q : ℕ} (vals : Fin q → Fin q) (r v : Fin q) :
    let vals' := fun r' => if r' = r then v else vals r'
    ∀ x : Fin q,
      Int.natAbs ((empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ)) ≤ 1 ∧
      (empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ) =
        (if v = x then 1 else 0) - (if vals r = x then 1 else 0) := by
  intro vals' x
  have hsplit1 := Finset.add_sum_erase Finset.univ
    (fun t : Fin q => if vals' t = x then (1 : ℤ) else 0) (Finset.mem_univ r)
  have hsplit2 := Finset.add_sum_erase Finset.univ
    (fun t : Fin q => if vals t = x then (1 : ℤ) else 0) (Finset.mem_univ r)
  have hrest : ∑ t ∈ Finset.univ.erase r, (if vals' t = x then (1 : ℤ) else 0) =
      ∑ t ∈ Finset.univ.erase r, (if vals t = x then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl (fun t ht => by simp [vals', (Finset.mem_erase.mp ht).1])
  have hc1 : (Finset.univ.filter (fun t : Fin q => vals' t = x)).card =
      ∑ t : Fin q, if vals' t = x then 1 else 0 := by
    rw [Finset.card_filter]
  have hc2 : (Finset.univ.filter (fun t : Fin q => vals t = x)).card =
      ∑ t : Fin q, if vals t = x then 1 else 0 := by
    rw [Finset.card_filter]
  have hr' : vals' r = v := by simp [vals']
  have heq_z : (empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ) =
      (if v = x then 1 else 0) - (if vals r = x then 1 else 0) := by
    unfold empiricalCounts
    rw [hc1, hc2]; push_cast
    rw [← hsplit1, ← hsplit2, hrest, hr']; ring
  refine ⟨by rw [heq_z]; split_ifs <;> decide, heq_z⟩

private lemma V_empQ_step_lip_aux {q : ℕ} (hq : 32 ≤ q) (vals : Fin q → Fin q) (r v : Fin q) :
    let vals' := fun r' => if r' = r then v else vals r'
    V_empQ q vals - (1 : ℚ) / (q : ℚ) ≤ V_empQ q vals' ∧
      V_empQ q vals' ≤ V_empQ q vals + (1 : ℚ) / (q : ℚ) := by
  intro vals'
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq0
  have hcnt_rel : ∀ x : Fin q,
      Int.natAbs ((empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ)) ≤ 1 ∧
      (empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ) =
        (if v = x then 1 else 0) - (if vals r = x then 1 else 0) :=
    V_empQ_step_cnt_rel vals r v
  have hmax_diff : ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℤ) -
      ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℤ) ≤ 1 ∧
      ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℤ) -
      ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℤ) ≤ 1 := by
    have hsup_le1 : Finset.univ.sup (empiricalCounts q vals') ≤
        Finset.univ.sup (empiricalCounts q vals) + 1 := by
      refine Finset.sup_le (fun x _ => ?_)
      have hx1 := (hcnt_rel x).1
      have hle : empiricalCounts q vals x ≤ Finset.univ.sup (empiricalCounts q vals) :=
        Finset.le_sup (Finset.mem_univ x)
      omega
    have hsup_le2 : Finset.univ.sup (empiricalCounts q vals) ≤
        Finset.univ.sup (empiricalCounts q vals') + 1 := by
      refine Finset.sup_le (fun x _ => ?_)
      have hx1 := (hcnt_rel x).1
      have hle : empiricalCounts q vals' x ≤ Finset.univ.sup (empiricalCounts q vals') :=
        Finset.le_sup (Finset.mem_univ x)
      omega
    omega
  have hdU_diff : |dU_empQ q vals' - dU_empQ q vals| ≤ (1 : ℚ) / (q : ℚ) := by
    have hnat_lip : ∀ a b : ℕ,
        |((Int.natAbs ((a : ℤ) - 1) : ℤ) - (Int.natAbs ((b : ℤ) - 1) : ℤ))| ≤
        |(a : ℤ) - (b : ℤ)| := fun a b => by
      rcases a with _ | a <;> rcases b with _ | b
      · simp
      · have h1 : Int.natAbs ((0 : ℤ) - 1) = 1 := rfl
        have h2 : Int.natAbs (((b + 1 : ℕ) : ℤ) - 1) = b := by omega
        have h3 : |(0 : ℤ) - ((b + 1 : ℕ) : ℤ)| = (b : ℤ) + 1 := by
          rw [abs_of_nonpos (by omega)]; omega
        simp only [Nat.cast_zero]
        rw [h1, h2, h3, abs_le]; constructor <;> omega
      · have h1 : Int.natAbs (((a + 1 : ℕ) : ℤ) - 1) = a := by omega
        have h2 : Int.natAbs ((0 : ℤ) - 1) = 1 := rfl
        have h3 : |((a + 1 : ℕ) : ℤ) - 0| = (a : ℤ) + 1 := by
          rw [abs_of_nonneg (by omega)]; omega
        simp only [Nat.cast_zero]
        rw [h1, h2, h3, abs_le]; constructor <;> omega
      · have h1 : Int.natAbs (((a + 1 : ℕ) : ℤ) - 1) = a := by omega
        have h2 : Int.natAbs (((b + 1 : ℕ) : ℤ) - 1) = b := by omega
        have h3 : |((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ)| = |(a : ℤ) - (b : ℤ)| := by
          congr 1; push_cast; ring
        rw [h1, h2, h3]
    have hsum_diff_Z : |(∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ)) -
        ∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)| ≤ 2 := by
      rw [← Finset.sum_sub_distrib]
      have htri := Finset.abs_sum_le_sum_abs
        (fun x : Fin q => (Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ) -
          (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)) Finset.univ
      have hsum_le2 : (∑ x : Fin q, |((Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ) -
          (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ))|) ≤ 2 := by
        have hle_pt : ∀ x : Fin q,
            |((Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ) -
              (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ))| ≤
            ((if x = v then (1 : ℤ) else 0) + (if x = vals r then (1 : ℤ) else 0)) := fun x => by
          have h1 := hnat_lip (empiricalCounts q vals' x) (empiricalCounts q vals x)
          have h2 := (hcnt_rel x).2
          refine le_trans h1 ?_
          rw [h2]
          by_cases hv : x = v <;> by_cases hr : x = vals r
          · subst hv; rw [← hr]; simp only [↓reduceIte]; norm_num
          · subst hv; simp only [hr, Ne.symm hr, ↓reduceIte]; norm_num
          · subst hr; simp only [hv, Ne.symm hv, ↓reduceIte]; norm_num
          · simp only [hv, hr, Ne.symm hv, Ne.symm hr, ↓reduceIte]; norm_num
        calc
          ∑ x : Fin q, _ ≤ ∑ x : Fin q,
              ((if x = v then (1 : ℤ) else 0) + (if x = vals r then (1 : ℤ) else 0)) :=
            Finset.sum_le_sum (fun x _ => hle_pt x)
          _ = 2 := by simp [Finset.sum_add_distrib]
      exact le_trans htri hsum_le2
    have hdiff_q : dU_empQ q vals' - dU_empQ q vals =
        ((((∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ)) -
          ∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)) : ℤ) : ℚ) /
          (2 * (q : ℚ)) := by
      unfold dU_empQ; dsimp only
      rw [Nat.cast_sum, Nat.cast_sum, Int.cast_sub, Int.cast_sum, Int.cast_sum]
      simp only [Int.cast_natCast]
      ring
    have hq_abs : |((((∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ)) -
        ∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)) : ℤ) : ℚ)| ≤ 2 := by
      exact_mod_cast hsum_diff_Z
    rw [hdiff_q, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 * (q : ℚ)),
      div_le_div_iff₀ (by positivity) hqR]
    nlinarith
  have hm1 : (1 - ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) / (q : ℚ)) -
      (1 : ℚ) / (q : ℚ) ≤
      1 - ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) / (q : ℚ) := by
    have h1 : ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) ≤
        ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) + 1 := by
      exact_mod_cast (by omega : Finset.univ.sup (empiricalCounts q vals') ≤
        Finset.univ.sup (empiricalCounts q vals) + 1)
    have hdiv : ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) / (q : ℚ) ≤
        ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) / (q : ℚ) +
          (1 : ℚ) / (q : ℚ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right h1 hqR.le
    linarith
  have hm2 : 1 - ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) / (q : ℚ) ≤
      (1 - ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) / (q : ℚ)) +
        (1 : ℚ) / (q : ℚ) := by
    have h1 : ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) ≤
        ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) + 1 := by
      exact_mod_cast (by omega : Finset.univ.sup (empiricalCounts q vals) ≤
        Finset.univ.sup (empiricalCounts q vals') + 1)
    have hdiv : ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) / (q : ℚ) ≤
        ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) / (q : ℚ) +
          (1 : ℚ) / (q : ℚ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right h1 hqR.le
    linarith
  rw [abs_le] at hdU_diff
  have hdU_lip1 : dU_empQ q vals - (1 : ℚ) / (q : ℚ) - (1 : ℚ) / (q : ℚ) ≤
      dU_empQ q vals' - (1 : ℚ) / (q : ℚ) := by linarith
  have hdU_lip2 : dU_empQ q vals' - (1 : ℚ) / (q : ℚ) ≤
      dU_empQ q vals - (1 : ℚ) / (q : ℚ) + (1 : ℚ) / (q : ℚ) := by linarith
  unfold V_empQ
  constructor
  · refine le_min ?_ ?_
    · exact le_trans (sub_le_sub_right (min_le_left _ _) _) hm1
    · exact le_trans (sub_le_sub_right (min_le_right _ _) _) hdU_lip1
  · exact le_trans (min_le_min hm2 hdU_lip2) (min_add_add_right _ _ _).le

private lemma V_empQ_step_cases_aux {q : ℕ} (hq : 32 ≤ q) (vals : Fin q → Fin q) (r v : Fin q) :
    let hq0 : 0 < q := by omega
    let vals' := fun r' => if r' = r then v else vals r'
    (isPureTuple q hq0 vals = true → v ≠ vals r →
      V_empQ q vals' = (1 : ℚ) / (q : ℚ) ∧
      isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 0) ∧
    (isLatinTuple q vals = true → v ≠ vals r →
      V_empQ q vals' = 0 ∧
      isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 1) := by
  intro hq0 vals'
  have hqR : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq0
  have hq32R : (32 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hcnt_rel : ∀ x : Fin q,
      Int.natAbs ((empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ)) ≤ 1 ∧
      (empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ) =
        (if v = x then 1 else 0) - (if vals r = x then 1 else 0) :=
    V_empQ_step_cnt_rel vals r v
  constructor
  · intro hp hne
    have hconst : ∀ r' : Fin q, vals r' = vals ⟨0, hq0⟩ := by
      unfold isPureTuple at hp; exact of_decide_eq_true hp
    let c0 := vals r
    have hvals_c0 : ∀ r', vals r' = c0 := fun r' => (hconst r').trans (hconst r).symm
    have hcnt_c0 : empiricalCounts q vals' c0 = q - 1 := by
      unfold empiricalCounts
      have hf : Finset.univ.filter (fun t : Fin q => vals' t = c0) = Finset.univ.erase r := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, vals']
        by_cases ht : t = r
        · subst ht; simp [hne, c0]
        · simp [ht, hvals_c0 t, c0]
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    have hcnt_v : empiricalCounts q vals' v = 1 := by
      unfold empiricalCounts
      have hf : Finset.univ.filter (fun t : Fin q => vals' t = v) = {r} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, vals']
        by_cases ht : t = r
        · subst ht; simp
        · simp [ht, hvals_c0 t, c0, hne.symm]
      rw [hf, Finset.card_singleton]
    have hcnt_0 : ∀ x : Fin q, x ≠ c0 → x ≠ v → empiricalCounts q vals' x = 0 :=
      fun x hx1 hx2 => by
        unfold empiricalCounts
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _
        dsimp [vals']
        split_ifs with ht
        · exact hx2.symm
        · rw [hvals_c0 t]; exact hx1.symm
    have hmaxC : Finset.univ.sup (empiricalCounts q vals') = q - 1 := by
      apply le_antisymm
      · refine Finset.sup_le (fun x _ => ?_)
        by_cases hx1 : x = c0
        · rw [hx1, hcnt_c0]
        · by_cases hx2 : x = v
          · rw [hx2, hcnt_v]; omega
          · rw [hcnt_0 x hx1 hx2]; omega
      · exact le_trans (le_of_eq hcnt_c0.symm) (Finset.le_sup (Finset.mem_univ c0))
    have hdU : dU_empQ q vals' = ((q - 2 : ℕ) : ℚ) / (q : ℚ) := by
      unfold dU_empQ
      have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) =
          2 * (q - 2) := by
        have hne_cv : c0 ≠ v := hne.symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0),
          ← Finset.add_sum_erase (Finset.univ.erase c0) _
            (Finset.mem_erase.mpr ⟨hne_cv.symm, Finset.mem_univ _⟩), hcnt_c0, hcnt_v]
        have hrest : ∑ x ∈ (Finset.univ.erase c0).erase v,
            Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = q - 2 := by
          have hpt : ∀ x ∈ (Finset.univ.erase c0).erase v,
              Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = 1 := fun x hx => by
            have hx2 : x ≠ v := (Finset.mem_erase.mp hx).1
            have hx1 : x ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            rw [hcnt_0 x hx1 hx2]; norm_num
          rw [Finset.sum_congr rfl hpt, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_cv.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_fin, smul_eq_mul, mul_one]
          omega
        omega
      rw [hsum]; push_cast; field [hqR.ne']
    have hc1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
    have hc2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
    have hV : V_empQ q vals' = 1 / (q : ℚ) := by
      unfold V_empQ; dsimp only; rw [hmaxC, hdU, hc1, hc2]
      have h1 : 1 - ((q : ℚ) - 1) / (q : ℚ) = 1 / (q : ℚ) := by field [hqR.ne']
      have h2 : 1 / (q : ℚ) ≤ ((q : ℚ) - 2) / (q : ℚ) - 1 / (q : ℚ) := by
        rw [show ((q : ℚ) - 2) / (q : ℚ) - 1 / (q : ℚ) = ((q : ℚ) - 3) / (q : ℚ) from by ring]
        exact div_le_div_of_nonneg_right (by linarith) hqR.le
      rw [h1, min_eq_left h2]
    have hnear : isNearPrototypeQ q vals' = true := by
      unfold isNearPrototypeQ; rw [hmaxC]; simp
    have hF : F_empQ q vals' = 0 := by
      unfold F_empQ; rw [hdU, hc2]
      have hneg : 2 - 4 * (((q : ℚ) - 2) / (q : ℚ)) ≤ 0 := by
        rw [div_eq_mul_inv]; nlinarith [inv_mul_cancel₀ hqR.ne']
      rw [max_eq_left hneg, min_eq_right zero_le_one]
    exact ⟨hV, hnear, hF⟩
  · intro hl hne
    have hsurj : ∀ x : Fin q, ∃ r' : Fin q, vals r' = x := by
      unfold isLatinTuple at hl; exact of_decide_eq_true hl
    have hbij : Function.Bijective vals := Finite.surjective_iff_bijective.mp hsurj
    have hcnt_orig : ∀ x : Fin q, empiricalCounts q vals x = 1 := fun x => by
      obtain ⟨r', hr'⟩ := hsurj x
      unfold empiricalCounts
      have hf : Finset.univ.filter (fun t : Fin q => vals t = x) = {r'} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ht => hbij.1 (ht.trans hr'.symm), fun ht => ht ▸ hr'⟩
      rw [hf, Finset.card_singleton]
    have hcnt_v : empiricalCounts q vals' v = 2 := by
      have h2 := (hcnt_rel v).2
      have h1 : empiricalCounts q vals v = 1 := hcnt_orig v
      simp only [↓reduceIte, hne.symm] at h2; omega
    have hcnt_r : empiricalCounts q vals' (vals r) = 0 := by
      have h2 := (hcnt_rel (vals r)).2
      have h1 : empiricalCounts q vals (vals r) = 1 := hcnt_orig (vals r)
      simp only [hne, ↓reduceIte] at h2; omega
    have hcnt_o : ∀ x : Fin q, x ≠ v → x ≠ vals r → empiricalCounts q vals' x = 1 :=
      fun x hx1 hx2 => by
        have h2 := (hcnt_rel x).2
        have h1 : empiricalCounts q vals x = 1 := hcnt_orig x
        simp only [hx1.symm, hx2.symm, ↓reduceIte] at h2; omega
    have hmaxC : Finset.univ.sup (empiricalCounts q vals') = 2 := by
      apply le_antisymm
      · refine Finset.sup_le (fun x _ => ?_)
        by_cases hx1 : x = v
        · rw [hx1, hcnt_v]
        · by_cases hx2 : x = vals r
          · rw [hx2, hcnt_r]; norm_num
          · rw [hcnt_o x hx1 hx2]; norm_num
      · exact le_trans (le_of_eq hcnt_v.symm) (Finset.le_sup (Finset.mem_univ v))
    have hdU : dU_empQ q vals' = (1 : ℚ) / (q : ℚ) := by
      unfold dU_empQ
      have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
          ← Finset.add_sum_erase (Finset.univ.erase v) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩), hcnt_v, hcnt_r]
        have hrest : ∑ x ∈ (Finset.univ.erase v).erase (vals r),
            Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = 0 :=
          Finset.sum_eq_zero (fun x hx => by
            have hx2 : x ≠ vals r := (Finset.mem_erase.mp hx).1
            have hx1 : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            rw [hcnt_o x hx1 hx2]; norm_num)
        rw [hrest]; norm_num
      rw [hsum]; push_cast; field [hqR.ne']
    have hV : V_empQ q vals' = 0 := by
      unfold V_empQ; rw [hmaxC, hdU, sub_self]
      have h0 : 0 ≤ 1 - (2 : ℚ) / (q : ℚ) := by
        rw [sub_nonneg, div_le_one hqR]; linarith
      exact min_eq_right h0
    have hnear : isNearPrototypeQ q vals' = true := by
      unfold isNearPrototypeQ; rw [hdU]; simp
    have hF : F_empQ q vals' = 1 := by
      unfold F_empQ; rw [hdU]
      have hge : 1 ≤ 2 - 4 * ((1 : ℚ) / (q : ℚ)) := by
        rw [one_div]; nlinarith [inv_mul_cancel₀ hqR.ne']
      rw [max_eq_right (by linarith), min_eq_left hge]
    exact ⟨hV, hnear, hF⟩

lemma V_empQ_pure_latin_and_err {q : ℕ} (hq : 32 ≤ q) (vals : Fin q → Fin q) :
    let hq0 : 0 < q := by omega
    (isPureTuple q hq0 vals = true → V_empQ q vals = 0 ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 0) ∧
    (isLatinTuple q vals = true → V_empQ q vals = -(1 : ℚ) / (q : ℚ) ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 1) ∧
    (isLatinTuple q vals = false → 0 ≤ V_empQ q vals) ∧
    (∀ (r : Fin q) (v : Fin q),
      let vals' := fun r' => if r' = r then v else vals r'
      (V_empQ q vals - (1 : ℚ) / (q : ℚ) ≤ V_empQ q vals' ∧
        V_empQ q vals' ≤ V_empQ q vals + (1 : ℚ) / (q : ℚ)) ∧
      (isPureTuple q hq0 vals = true → v ≠ vals r →
        V_empQ q vals' = (1 : ℚ) / (q : ℚ) ∧
        isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 0) ∧
      (isLatinTuple q vals = true → v ≠ vals r →
        V_empQ q vals' = 0 ∧
        isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 1)) := by
  intro hq0
  refine ⟨V_empQ_pure_aux hq vals, V_empQ_latin_aux hq vals, V_empQ_nonlatin_aux hq vals,
    fun r v => ?_⟩
  exact ⟨V_empQ_step_lip_aux hq vals r v, V_empQ_step_cases_aux hq vals r v⟩

abbrev ProbeNoiseSpace (P : CompilerParams) : Type :=
  (Fin P.lSig → DisjointErrIdx P.q) × (Fin P.q ↪ Fin P.T_tag)

noncomputable def probeNoiseProb (P : CompilerParams) (η : ProbeNoiseSpace P) : ℝ :=
  (∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (η.1 ℓ)) *
    (1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ))

def probeNoiseTuple (P : CompilerParams) (rawRow : Fin P.q → Fin 4 → Fin P.q)
    (C_sig : Fin P.lSig → Fin P.q → Fin P.q) (η : ProbeNoiseSpace P) : Fin P.q → Fin P.M0 :=
  fun r => mainIdxEncode P (rawRow r) (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r) (η.2 r)

lemma probeNoiseProb_props (P : CompilerParams)
    (_rawRow : Fin P.q → Fin 4 → Fin P.q) (C_sig : Fin P.lSig → Fin P.q → Fin P.q) :
    IsProbDist (probeNoiseProb P) ∧
    (∀ (ℓ0 : Fin P.lSig) (idx0 : DisjointErrIdx P.q),
      (∑ η : ProbeNoiseSpace P, if η.1 ℓ0 = idx0 then probeNoiseProb P η else 0) =
      disjointErrSigDist P ℓ0 idx0) ∧
    (∀ (r : Fin P.q) (sig : Fin P.lSig → Fin P.q) (t : Fin P.T_tag),
      (∑ η : ProbeNoiseSpace P,
        if (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r) = sig ∧ η.2 r = t
        then probeNoiseProb P η else 0) =
      (∏ ℓ : Fin P.lSig, gibbsSigCenterProb P ℓ (C_sig ℓ r) (sig ℓ)) * (1 / (P.T_tag : ℝ))) := by
  classical
  have hdt := distinctTagDist_props P
  have hcard_pos : 0 < Fintype.card (Fin P.q ↪ Fin P.T_tag) := hdt.2.1
  have hcard_posR : (0 : ℝ) < (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  have hpi_prob := prod_pi_isProbDist (fun _ : Fin P.lSig => DisjointErrIdx P.q)
    (disjointErrSigDist P) (fun ℓ => (disjointErrSigDist_props P ℓ).1)
  have hpTag : IsProbDist (fun _ : Fin P.q ↪ Fin P.T_tag =>
      1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)) := hdt.2.2.1
  have hprob : IsProbDist (probeNoiseProb P) := by
    refine ⟨fun η => mul_nonneg (hpi_prob.1 η.1) (hpTag.1 η.2), ?_⟩
    unfold probeNoiseProb
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hpTag.2, mul_one]
    exact hpi_prob.2
  refine ⟨hprob, ?_, ?_⟩
  · intro ℓ0 idx0
    unfold probeNoiseProb
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ e : Fin P.lSig → DisjointErrIdx P.q, ∑ t : Fin P.q ↪ Fin P.T_tag,
        if e ℓ0 = idx0 then (∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ)) *
          (1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)) else 0) =
        ∑ e : Fin P.lSig → DisjointErrIdx P.q,
          if e ℓ0 = idx0 then ∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ) else 0 := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : e ℓ0 = idx0
      · simp only [he, ↓reduceIte, ← Finset.mul_sum, hpTag.2, mul_one]
      · simp [he]
    rw [hsplit]
    exact prod_pi_eval_marginal (fun _ : Fin P.lSig => DisjointErrIdx P.q)
      (disjointErrSigDist P) (fun ℓ => (disjointErrSigDist_props P ℓ).1) ℓ0 idx0
  · intro r sig t
    unfold probeNoiseProb
    rw [Fintype.sum_prod_type]
    have hfactor : (∑ e : Fin P.lSig → DisjointErrIdx P.q, ∑ f : Fin P.q ↪ Fin P.T_tag,
        if (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig ∧ f r = t then
          (∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ)) *
            (1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ))
        else 0) =
        (∑ e : Fin P.lSig → DisjointErrIdx P.q,
          if (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig then
            ∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ) else 0) *
        (∑ f : Fin P.q ↪ Fin P.T_tag,
          if f r = t then 1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig
      · simp only [he, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun f _ => by split_ifs <;> ring)
      · simp [he]
    rw [hfactor, hdt.2.2.2 r t]
    congr 1
    have hpi_sum := (Fintype.prod_sum (fun ℓ (idx : DisjointErrIdx P.q) =>
      if applyDisjointErr (C_sig ℓ) idx r = sig ℓ then disjointErrSigDist P ℓ idx else 0)).symm
    have hlhs_eq : (∑ e : Fin P.lSig → DisjointErrIdx P.q,
        if (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig then
          ∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ) else 0) =
        ∑ e : Fin P.lSig → DisjointErrIdx P.q, ∏ ℓ : Fin P.lSig,
          if applyDisjointErr (C_sig ℓ) (e ℓ) r =
              sig ℓ then disjointErrSigDist P ℓ (e ℓ) else 0 := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig
      · simp only [he, ↓reduceIte]
        refine Finset.prod_congr rfl (fun ℓ _ => ?_)
        have hℓ : applyDisjointErr (C_sig ℓ) (e ℓ) r = sig ℓ := congrFun he ℓ
        simp [hℓ]
      · simp only [he, ↓reduceIte]
        have hex : ∃ ℓ0 : Fin P.lSig, applyDisjointErr (C_sig ℓ0) (e ℓ0) r ≠ sig ℓ0 := by
          by_contra hall
          apply he; funext ℓ; by_contra hne; exact hall ⟨ℓ, hne⟩
        obtain ⟨ℓ0, hℓ0⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ ℓ0) ?_
        simp [hℓ0]
    rw [hlhs_eq, hpi_sum]
    refine Finset.prod_congr rfl (fun ℓ _ => (disjointErrSigDist_props P ℓ).2 (C_sig ℓ) r (sig ℓ))

lemma probeHeightQ_disjoint_err_lower (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T) (hr : P.numRels =
        (opRelList T).length)
    (rawRow : Fin P.q → Fin 4 → Fin P.q) (C_sig : Fin P.lSig → Fin P.q → Fin P.q)
    (hraw_valid : ∀ s : Fin 4,
      isPureTuple P.q (lt_of_lt_of_le (by norm_num) P.q_ge_32) (fun r => rawRow r s) = true ∨
      isLatinTuple P.q (fun r => rawRow r s) = true) :
    let xs := probeNoiseTuple P rawRow C_sig
    (∀ η : ProbeNoiseSpace P, isValidProbe P (xs η) = true) ∧
    (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
      ((probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
      (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
      (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) ∧
    ((∀ s : Fin 4, isLatinTuple P.q (fun r => rawRow r s) = true) →
      0 ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P))) := by
  classical
  intro xs
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hq32 := P.q_ge_32
  have hpn := probeNoiseProb_props P rawRow C_sig
  have hvalid : ∀ η : ProbeNoiseSpace P, isValidProbe P (xs η) = true := by
    intro η
    unfold isValidProbe
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro r1 r2 htag
      have h1 := mainTag_mainIdxEncode P (rawRow r1)
        (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r1) (η.2 r1)
      have h2 := mainTag_mainIdxEncode P (rawRow r2)
        (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r2) (η.2 r2)
      dsimp [xs, probeNoiseTuple] at htag
      rw [h1, h2] at htag
      exact η.2.injective htag
    · intro s
      have hraw_eq : (fun r => mainRaw P (xs η r).1 s) = fun r => rawRow r s := by
        funext r; exact mainRaw_mainIdxEncode P (rawRow r)
          (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r) (η.2 r) s
      rw [hraw_eq]
      exact hraw_valid s
  have hsig_eq : ∀ η (ℓ : Fin P.lSig),
      (fun r => mainSig P (xs η r).1 ℓ) = applyDisjointErr (C_sig ℓ) (η.1 ℓ) := fun η ℓ => by
    funext r; exact mainSig_mainIdxEncode P (rawRow r)
      (fun ℓ' => applyDisjointErr (C_sig ℓ') (η.1 ℓ') r) (η.2 r) ℓ
  have hraw_slot_eq : ∀ η (ℓ : Fin P.lSig),
      (fun r => mainRaw P (xs η r).1 (sigRawSlot P ℓ)) = fun r => rawRow r (sigRawSlot P ℓ) :=
    fun η ℓ => by
      funext r; exact mainRaw_mainIdxEncode P (rawRow r)
        (fun ℓ' => applyDisjointErr (C_sig ℓ') (η.1 ℓ') r) (η.2 r) (sigRawSlot P ℓ)
  have hds_eq : permTestDs P = ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * permTestDeltaL P ℓ := by
    unfold permTestDs
    refine Finset.sum_congr rfl (fun ℓ _ => (permTestDeltaL_props P ℓ).2.2.1.symm)
  have hdiff_pt : ∀ η : ProbeNoiseSpace P,
      (probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P) =
      (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
      (P.eps : ℝ) * (probePsiQ T P (xs η) : ℝ) := by
    intro η
    unfold probeHeightQ
    push_cast
    have hlin : ∀ A B C D : ℝ, (A + B + C) - (A + D) = (B - D) + C := fun _ _ _ _ => by ring
    rw [hds_eq]
    simp_rw [hsig_eq η, hraw_slot_eq η]
    rw [hlin]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ℓ _ => by ring)
  have hsum_eq : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
      ((probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
      (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
      (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) := by
    simp_rw [hdiff_pt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      have hterm1 : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η * ((P.aSig ℓ.1 : ℝ) *
          ((V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) -
            (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ))) =
          (P.aSig ℓ.1 : ℝ) * ((∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ)) -
            (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
        have hpull : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η * ((P.aSig ℓ.1 : ℝ) *
            ((V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) -
              (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) -
              permTestDeltaL P ℓ))) =
            (P.aSig ℓ.1 : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              ((V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) -
                (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) -
                permTestDeltaL P ℓ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun η _ => by ring)
        rw [hpull]
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpn.1.2, one_mul]
      rw [hterm1]
      congr 3
      have hsplit_idx : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ)) =
          ∑ idx : DisjointErrIdx P.q, (∑ η : ProbeNoiseSpace P,
            if η.1 ℓ = idx then probeNoiseProb P η else 0) *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ) := by
        have hpt : ∀ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) =
            ∑ idx : DisjointErrIdx P.q, (if η.1 ℓ = idx then probeNoiseProb P η else 0) *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ) := fun η => by
          rw [Finset.sum_eq_single (η.1 ℓ)]
          · simp
          · intro idx _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun η _ => hpt η), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun idx _ => (Finset.sum_mul _ _ _).symm)
      rw [hsplit_idx]
      refine Finset.sum_congr rfl (fun idx _ => by rw [hpn.2.1 ℓ idx])
    · refine Finset.sum_congr rfl (fun η _ => by ring)
  refine ⟨hvalid, hsum_eq, ?_⟩
  intro hall_latin
  rw [hsum_eq]
  have hV_raw : ∀ ℓ : Fin P.lSig,
      (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) = -(1 : ℝ) / (P.q : ℝ) := fun ℓ => by
    have hv := (V_empQ_pure_latin_and_err hq32 (fun r => rawRow r (sigRawSlot P ℓ))).2.1
      (hall_latin (sigRawSlot P ℓ))
    exact_mod_cast hv.1
  have hV_sig_ge : ∀ ℓ : Fin P.lSig,
      (isLatinTuple P.q (C_sig ℓ) = true →
        (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) =
        -(1 : ℝ) / (P.q : ℝ) + permTestDeltaL P ℓ) ∧
      (isLatinTuple P.q (C_sig ℓ) = false →
        -(permTestDeltaL P ℓ) ≤ ∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) := by
    intro ℓ
    have hd_prop := (disjointErrSigDist_props P ℓ).1
    have hV_props := V_empQ_pure_latin_and_err hq32 (C_sig ℓ)
    have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
    have hqm1R : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P.q - 1)
    have hcard_alt : Fintype.card { a : Fin P.q // a.1 ≠ 0 } = P.q - 1 := by
      have h1 : Fintype.card { a : Fin P.q // a.1 ≠ 0 } =
          (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)).card := Fintype.card_subtype _
      have h2 : (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)) =
          Finset.univ.erase ⟨0, hq⟩ := by ext a; simp [Fin.ext_iff]
      rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    constructor
    · intro hl
      have hl0 : (V_empQ P.q (C_sig ℓ) : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
        exact_mod_cast (hV_props.2.1 hl).1
      rw [Fintype.sum_option]
      have hnone : disjointErrSigDist P ℓ none *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) none) : ℝ) =
          (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (-(1 : ℝ) / (P.q : ℝ)) := by
        simp [disjointErrSigDist, applyDisjointErr, hl0]
      have hsome : ∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
          disjointErrSigDist P ℓ (some p) *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) = 0 := by
        refine Finset.sum_eq_zero (fun p _ => ?_)
        have hne : C_sig ℓ p.1 + p.2.1 ≠ C_sig ℓ p.1 :=
          fin_add_ne_self (C_sig ℓ p.1) p.2.1 p.2.2
        have hv0 : V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) = 0 :=
          ((hV_props.2.2.2 p.1 (C_sig ℓ p.1 + p.2.1)).2.2 hl hne).1
        simp only [hv0, Rat.cast_zero, mul_zero]
      rw [hnone, hsome, add_zero]
      field [hqR.ne']
    · intro hnl
      have h0_le : 0 ≤ (V_empQ P.q (C_sig ℓ) : ℝ) := by exact_mod_cast hV_props.2.2.1 hnl
      rw [Fintype.sum_option]
      have hnone : (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q (C_sig ℓ) : ℝ) ≤
          disjointErrSigDist P ℓ none * (V_empQ P.q (applyDisjointErr (C_sig ℓ) none) : ℝ) :=
        le_rfl
      have hsome : -((P.q : ℝ) * permTestDeltaL P ℓ) * (1 / (P.q : ℝ)) +
          ((P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q (C_sig ℓ) : ℝ) ≤
          ∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
            disjointErrSigDist P ℓ (some p) *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) := by
        have hpt : ∀ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
            disjointErrSigDist P ℓ (some p) *
              ((V_empQ P.q (C_sig ℓ) : ℝ) - 1 / (P.q : ℝ)) ≤
            disjointErrSigDist P ℓ (some p) *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) := fun p => by
          refine mul_le_mul_of_nonneg_left ?_ (hd_prop.1 (some p))
          have hlip : (V_empQ P.q (C_sig ℓ) : ℝ) - 1 / (P.q : ℝ) ≤
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) := by
            have hq_lip : V_empQ P.q (C_sig ℓ) - (1 : ℚ) / (P.q : ℚ) ≤
                V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) := by
              dsimp [applyDisjointErr]
              exact ((hV_props.2.2.2 p.1 (C_sig ℓ p.1 + p.2.1)).1).1
            have hcast : ((V_empQ P.q (C_sig ℓ) - (1 : ℚ) / (P.q : ℚ) : ℚ) : ℝ) ≤
                (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) :=
              Rat.cast_le.mpr hq_lip
            push_cast at hcast
            exact hcast
          exact hlip
        have hsum_some : ∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
            disjointErrSigDist P ℓ (some p) = (P.q : ℝ) * permTestDeltaL P ℓ := by
          dsimp [disjointErrSigDist]
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, hcard_alt, Fintype.card_fin,
            nsmul_eq_mul]
          field [hqm1R.ne']
        have h1 := Finset.sum_le_sum
          (s := (Finset.univ : Finset (Fin P.q × { a : Fin P.q // a.1 ≠ 0 })))
          (fun p _ => hpt p)
        rw [← Finset.sum_mul, hsum_some] at h1
        linarith
      have hnone_nn : 0 ≤ (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q (C_sig ℓ) : ℝ) :=
        mul_nonneg (by linarith [(permTestDeltaL_props P ℓ).2.1]) h0_le
      have hq_cancel : -((P.q : ℝ) * permTestDeltaL P ℓ) * (1 / (P.q : ℝ)) =
          -permTestDeltaL P ℓ := by
        field [hqR.ne']
      nlinarith
  by_cases h_all_C_latin : ∀ ℓ : Fin P.lSig, isLatinTuple P.q (C_sig ℓ) = true
  · have hterm_0 : ∀ ℓ : Fin P.lSig,
        (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ = 0 :=
      fun ℓ => by rw [(hV_sig_ge ℓ).1 (h_all_C_latin ℓ), hV_raw ℓ]; ring
    have hpsi_nn : ∀ η : ProbeNoiseSpace P, 0 ≤ (probePsiQ T P (xs η) : ℝ) := by
      intro η
      exact_mod_cast (by
        unfold probePsiQ
        have hsig_near : ∀ ℓ : Fin P.lSig,
            isNearPrototypeQ P.q (fun r => mainSig P (xs η r).1 ℓ) = true ∧
            F_empQ P.q (fun r => mainSig P (xs η r).1 ℓ) = 1 := fun ℓ => by
          rw [hsig_eq η ℓ]
          have hV_ℓ := V_empQ_pure_latin_and_err hq32 (C_sig ℓ)
          cases hidx : η.1 ℓ with
          | none =>
            have h1 := hV_ℓ.2.1 (h_all_C_latin ℓ)
            exact ⟨h1.2.1, h1.2.2⟩
          | some p =>
            have hne : C_sig ℓ p.1 + p.2.1 ≠ C_sig ℓ p.1 :=
              fin_add_ne_self (C_sig ℓ p.1) p.2.1 p.2.2
            have h1 := (hV_ℓ.2.2.2 p.1 (C_sig ℓ p.1 + p.2.1)).2.2 (h_all_C_latin ℓ) hne
            exact ⟨h1.2.1, h1.2.2⟩
        have hnear_all : (List.finRange P.lSig).all
            (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs η r).1 ℓ)) = true := by
          rw [List.all_eq_true]
          intro ℓ _; exact (hsig_near ℓ).1
        have hraw3_nl : isPureTuple P.q hq (fun r => mainRaw P (xs η r).1 3) = false := by
          rw [hraw_slot_eq η ⟨0, P.lSig_pos⟩ |> fun _ =>
            (show (fun r => mainRaw P (xs η r).1 3) = fun r => rawRow r 3 from by
              funext r; exact mainRaw_mainIdxEncode P (rawRow r) _ _ 3)]
          have hl := (V_empQ_pure_latin_and_err hq32 (fun r => rawRow r 3)).2.1 (hall_latin 3)
          by_contra hp
          have hp_t : isPureTuple P.q hq (fun r => rawRow r 3) = true := by
            cases hc : isPureTuple P.q hq (fun r => rawRow r 3)
            · contradiction
            · rfl
          have hpF := (V_empQ_pure_latin_and_err hq32 (fun r => rawRow r 3)).1 hp_t
          linarith [hl.2.2, hpF.2.2]
        have hzR : ∀ i : Fin 3, F_empQ P.q (fun r => mainRaw P (xs η r).1 ⟨i.1, by omega⟩) = 1 :=
          fun i => by
            have hreq : (fun r => mainRaw P (xs η r).1 ⟨i.1, by omega⟩) =
                fun r => rawRow r ⟨i.1, by omega⟩ := by
              funext r; exact mainRaw_mainIdxEncode P (rawRow r) _ _ _
            rw [hreq]
            exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hall_latin ⟨i.1, by omega⟩)).2.2
        have hzS : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1),
            F_empQ P.q (fun r => mainSig P (xs η r).1 ⟨ℓ.1,
                by unfold CompilerParams.lSig; exact ℓ.2⟩) = 1 :=
          fun ℓ => (hsig_near ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩).2
        simp only [hnear_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hraw3_nl]
        have hpsi_ge0 : ∀ j : ℕ, 0 ≤ psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T)
            T.accept j (fun i => F_empQ P.q (fun r => mainRaw P (xs η r).1 ⟨i.1, by omega⟩))
            (fun ℓ => F_empQ P.q (fun r => mainSig P (xs η r).1
              ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) := fun j => by
          have hfunR : (fun i : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs η r).1
              ⟨i.1, by omega⟩)) = fun _ => 1 := by ext i; exact hzR i
          have hfunS : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) => F_empQ P.q (fun r => mainSig P
              (xs η r).1 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) = fun _ => 1 := by
            ext ℓ; exact hzS ℓ
          rw [hfunR, hfunS]
          have hread1 : ∀ u : ℕ, u = 0 ∨ u < P.nOps → ∀ i : Fin 3,
              (if u = 0 then (1 : ℚ)
               else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then 1 else 0) = 1 := by
            intro u hu i
            split_ifs with h0 h1
            · rfl
            · rfl
            · exfalso
              rcases hu with rfl | hu
              · exact h0 rfl
              · have hi := i.2; omega
          unfold psiPolyQ
          dsimp only
          refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
          · split_ifs <;> norm_num
          · refine Finset.sum_nonneg (fun r _ => ?_)
            split_ifs <;> first | exact le_rfl | exact sq_nonneg _
          · refine le_of_eq (Eq.symm (Finset.sum_eq_zero (fun idx _ => ?_)))
            have hlt := opRelList_lt T (opRelList T)[idx] (List.getElem_mem idx.2)
            rw [hread1 _ (Or.inr (hn ▸ hlt.1)) 0, hread1 _ (Or.inr (hn ▸ hlt.2.1)) 1,
              hread1 _ (Or.inr (hn ▸ hlt.2.2)) 0, hread1 0 (Or.inl rfl) 1]
            ring
          · refine le_of_eq (Eq.symm (Finset.sum_eq_zero (fun u _ => ?_)))
            rw [hread1 u.1 (Or.inr u.2) 0, hread1 u.1 (Or.inr u.2) 2,
              hread1 0 (Or.inl rfl) 0, hread1 0 (Or.inl rfl) 2]
            ring
          · refine le_of_eq (Eq.symm (Finset.sum_eq_zero (fun rd _ => ?_)))
            have hlt : wordNameIdx T rd.1.1 < P.nOps := hn ▸ wordNameIdx_lt T rd.1.1
            rw [hread1 _ (Or.inr hlt) 0, hread1 _ (Or.inr hlt) 1, hread1 _ (Or.inr hlt) 2,
              hread1 0 (Or.inl rfl) 0, hread1 0 (Or.inl rfl) 1, hread1 0 (Or.inl rfl) 2]
            ring
        cases hfind : findAffineDatum P.q P.mWords (probeObservedMarker P (xs η)) with
        | none => exact Nat.cast_nonneg _
        | some j => exact hpsi_ge0 j : (0 : ℚ) ≤ probePsiQ T P (xs η))
    have hsum_main0 : (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) = 0 :=
      Finset.sum_eq_zero (fun ℓ _ => by rw [hterm_0 ℓ, mul_zero])
    rw [hsum_main0, zero_add]
    exact mul_nonneg (Rat.cast_nonneg.mpr P.eps_pos.le) (Finset.sum_nonneg (fun η _ =>
      mul_nonneg (hpn.1.1 η) (hpsi_nn η)))
  · have hex_nl : ∃ ℓ0 : Fin P.lSig, isLatinTuple P.q (C_sig ℓ0) = false := by
      by_contra hall
      apply h_all_C_latin; intro ℓ
      cases hc : isLatinTuple P.q (C_sig ℓ)
      · exfalso; exact hall ⟨ℓ, hc⟩
      · rfl
    obtain ⟨ℓ0, hℓ0⟩ := hex_nl
    have hterm_ge0 : ∀ ℓ : Fin P.lSig,
        0 ≤ (P.aSig ℓ.1 : ℝ) *
          ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
            (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
      intro ℓ
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rw [hV_raw ℓ]
      by_cases hl : isLatinTuple P.q (C_sig ℓ) = true
      · rw [(hV_sig_ge ℓ).1 hl]; ring_nf; exact le_rfl
      · have hlf : isLatinTuple P.q (C_sig ℓ) = false := Bool.eq_false_iff.mpr hl
        have h1 := (hV_sig_ge ℓ).2 hlf
        have h2 := (permTestDeltaL_props P ℓ).2.1
        have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
        have h3 : 2 * permTestDeltaL P ℓ ≤ 1 / (P.q : ℝ) := by
          rw [le_div_iff₀ hqR]; linarith
        rw [neg_div]
        linarith
    have hterm_ℓ0 : 32 ≤ (P.aSig ℓ0.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ0 idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ0) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ0)) : ℝ) - permTestDeltaL P ℓ0) := by
      rw [hV_raw ℓ0]
      have h1 := (hV_sig_ge ℓ0).2 hℓ0
      have h2 := (permTestDeltaL_props P ℓ0).2.1
      have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
      have hdiff : 1 / (2 * (P.q : ℝ)) ≤
          (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ0 idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ0) idx) : ℝ)) -
          (-(1 : ℝ) / (P.q : ℝ)) - permTestDeltaL P ℓ0 := by
        have h2d : 2 * permTestDeltaL P ℓ0 ≤ 1 / (2 * (P.q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hhalf : 1 / (P.q : ℝ) - 1 / (2 * (P.q : ℝ)) = 1 / (2 * (P.q : ℝ)) := by
          field [hqR.ne']
        rw [neg_div]
        linarith
      have ha_ge : (64 : ℝ) * (P.q : ℝ) ≤ (P.aSig ℓ0.1 : ℝ) := by
        exact_mod_cast (show 64 * P.q ≤ P.aSig ℓ0.1 from by
          unfold CompilerParams.aSig CompilerParams.wSig
          have h1' : 1 ≤ 2 ^ ℓ0.1 := Nat.one_le_two_pow; nlinarith)
      have ha_prod : 32 ≤ (P.aSig ℓ0.1 : ℝ) * (1 / (2 * (P.q : ℝ))) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      exact le_trans ha_prod (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
    have hsum_ge32 : 32 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
      have hsingle := Finset.single_le_sum (fun ℓ _ => hterm_ge0 ℓ) (Finset.mem_univ ℓ0)
      linarith
    have hpsi_ge : -1 ≤ (P.eps : ℝ) *
        ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) := by
      have hpt : ∀ η : ProbeNoiseSpace P, -(P.K : ℝ) ≤ (probePsiQ T P (xs η) : ℝ) := fun η => by
        have habs : |(probePsiQ T P (xs η) : ℝ)| ≤ (P.K : ℝ) := by
          exact_mod_cast abs_probePsiQ_le_K T P hm hn hr (xs η)
        exact (abs_le.mp habs).1
      have hsum_K : -(P.K : ℝ) ≤ ∑ η : ProbeNoiseSpace P,
          probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) := by
        calc
          -(P.K : ℝ) = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (-(P.K : ℝ)) := by
              rw [← Finset.sum_mul, hpn.1.2, one_mul]
          _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) :=
              Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (hpt η) (hpn.1.1 η))
      have heps_nn : 0 ≤ (P.eps : ℝ) := Rat.cast_nonneg.mpr P.eps_pos.le
      have heK : (P.eps : ℝ) * (P.K : ℝ) ≤ 1 := by exact_mod_cast P.eps_mul_K_lt_one.le
      nlinarith
    linarith

noncomputable def condRightDist {α β : Type*} [Fintype α] [Fintype β]
    (γ : α × β → ℝ) (b : β) (a : α) : ℝ :=
  if margRight γ b = 0 then 1 / (Fintype.card α : ℝ)
  else γ (a, b) / margRight γ b

lemma condRightDist_props {α β : Type*} [Fintype α] [Fintype β]
    {γ : α × β → ℝ} (hγ : IsProbDist γ) :
    (∀ b, IsProbDist (condRightDist γ b)) ∧
    (∀ a, ∑ b : β, margRight γ b * condRightDist γ b a = margLeft γ a) := by
  classical
  have hcard_pos : 0 < Fintype.card α := by
    by_contra h0
    have hc0 : Fintype.card α = 0 := Nat.eq_zero_of_not_pos h0
    have hu : (Finset.univ : Finset α) = ∅ := Finset.card_eq_zero.mp (by simpa using hc0)
    have hs := hγ.2
    rw [Fintype.sum_prod_type, hu, Finset.sum_empty] at hs
    norm_num at hs
  have hcard_posR : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hcard_pos
  constructor
  · intro b
    by_cases hb : margRight γ b = 0
    · refine ⟨fun a => by simp only [condRightDist, hb, ↓reduceIte]; positivity, ?_⟩
      simp only [condRightDist, hb, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one_div, div_self hcard_posR.ne']
    · refine ⟨fun a => by
        simp only [condRightDist, hb, ↓reduceIte]
        exact div_nonneg (hγ.1 (a, b)) ((margRight_isProbDist hγ).1 b), ?_⟩
      simp only [condRightDist, hb, ↓reduceIte, ← finset_sum_div]
      exact div_self hb
  · intro a
    unfold margLeft
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : margRight γ b = 0
    · have h0 : γ (a, b) = 0 := by
        have hsum : ∑ a' : α, γ (a', b) = margRight γ b := rfl
        rw [hb] at hsum
        exact le_antisymm (le_trans (Finset.single_le_sum (fun a' _ => hγ.1 (a', b))
          (Finset.mem_univ a)) hsum.le) (hγ.1 (a, b))
      rw [hb, zero_mul, h0]
    · simp only [condRightDist, hb, ↓reduceIte]
      exact mul_div_cancel₀ _ hb

noncomputable def couplingGlue {Ω₁ Ω₂ Ω₃ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
    (γ₁ : Ω₁ × Ω₂ → ℝ) (γ₂ : Ω₂ × Ω₃ → ℝ) (p : Ω₁ × Ω₃) : ℝ :=
  ∑ x₂ : Ω₂, if margRight γ₁ x₂ = 0 then 0 else γ₁ (p.1, x₂) * γ₂ (x₂, p.2) / margRight γ₁ x₂

private lemma couplingGlue_props {Ω₁ Ω₂ Ω₃ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
    {γ₁ : Ω₁ × Ω₂ → ℝ} {γ₂ : Ω₂ × Ω₃ → ℝ} (hγ₁ : IsProbDist γ₁) (hγ₂ : IsProbDist γ₂)
    (hmatch : margRight γ₁ = margLeft γ₂) :
    IsProbDist (couplingGlue γ₁ γ₂) ∧
    margLeft (couplingGlue γ₁ γ₂) = margLeft γ₁ ∧
    margRight (couplingGlue γ₁ γ₂) = margRight γ₂ ∧
    (∀ (f : Ω₁ → Ω₂ → ℝ) (g : Ω₂ → Ω₃ → ℝ) (h : Ω₁ → Ω₃ → ℝ),
      (∀ x₁ x₂ x₃, h x₁ x₃ ≤ f x₁ x₂ + g x₂ x₃) →
      ∑ p : Ω₁ × Ω₃, couplingGlue γ₁ γ₂ p * h p.1 p.2 ≤
        (∑ p : Ω₁ × Ω₂, γ₁ p * f p.1 p.2) + ∑ p : Ω₂ × Ω₃, γ₂ p * g p.1 p.2) := by
  have hm_prob : IsProbDist (margRight γ₁) := margRight_isProbDist hγ₁
  have hm_zero_γ2 : ∀ x₂ x₃, margRight γ₁ x₂ = 0 → γ₂ (x₂, x₃) = 0 := fun x₂ x₃ hx => by
    have hsum : ∑ x3' : Ω₃, γ₂ (x₂, x3') = margLeft γ₂ x₂ := rfl
    rw [← hmatch, hx] at hsum
    exact le_antisymm (le_trans (Finset.single_le_sum (fun x3' _ => hγ₂.1 (x₂, x3'))
      (Finset.mem_univ x₃)) hsum.le) (hγ₂.1 (x₂, x₃))
  have hm_zero_γ1 : ∀ x₁ x₂, margRight γ₁ x₂ = 0 → γ₁ (x₁, x₂) = 0 := fun x₁ x₂ hx => by
    have hsum : ∑ x1' : Ω₁, γ₁ (x1', x₂) = margRight γ₁ x₂ := rfl
    rw [hx] at hsum
    exact le_antisymm (le_trans (Finset.single_le_sum (fun x1' _ => hγ₁.1 (x1', x₂))
      (Finset.mem_univ x₁)) hsum.le) (hγ₁.1 (x₁, x₂))
  have hml : margLeft (couplingGlue γ₁ γ₂) = margLeft γ₁ := by
    ext x₁; unfold margLeft couplingGlue; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    by_cases hx : margRight γ₁ x₂ = 0
    · simp [hx, hm_zero_γ1 x₁ x₂ hx]
    · simp only [hx, ↓reduceIte]
      have hdiv : (∑ x₃ : Ω₃, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) =
          γ₁ (x₁, x₂) * (∑ x₃ : Ω₃, γ₂ (x₂, x₃)) / margRight γ₁ x₂ := by
        rw [← finset_sum_div, ← Finset.mul_sum]
      have hml2 : ∑ x₃ : Ω₃, γ₂ (x₂, x₃) = margRight γ₁ x₂ := by rw [hmatch]; rfl
      rw [hdiv, hml2, mul_div_cancel_right₀ _ hx]
  have hmr : margRight (couplingGlue γ₁ γ₂) = margRight γ₂ := by
    ext x₃; unfold margRight couplingGlue; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    by_cases hx : margRight γ₁ x₂ = 0
    · simp [hx, hm_zero_γ2 x₂ x₃ hx]
    · simp only [hx, ↓reduceIte]
      have hdiv : (∑ x₁ : Ω₁, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) =
          (∑ x₁ : Ω₁, γ₁ (x₁, x₂)) * γ₂ (x₂, x₃) / margRight γ₁ x₂ := by
        rw [← finset_sum_div, ← Finset.sum_mul]
      have hmr1 : ∑ x₁ : Ω₁, γ₁ (x₁, x₂) = margRight γ₁ x₂ := rfl
      rw [hdiv, hmr1, mul_comm, mul_div_cancel_right₀ _ hx]
  have hprob : IsProbDist (couplingGlue γ₁ γ₂) := by
    refine ⟨fun p => Finset.sum_nonneg (fun x₂ _ => by
      split_ifs with hx
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hγ₁.1 _) (hγ₂.1 _)) (hm_prob.1 x₂)), ?_⟩
    rw [Fintype.sum_prod_type]
    have h1 : (∑ x₁ : Ω₁, ∑ x₃ : Ω₃, couplingGlue γ₁ γ₂ (x₁, x₃)) =
        ∑ x₁ : Ω₁, margLeft (couplingGlue γ₁ γ₂) x₁ := rfl
    rw [h1, hml]; exact (margLeft_isProbDist hγ₁).2
  refine ⟨hprob, hml, hmr, fun f g h htri => ?_⟩
  rw [Fintype.sum_prod_type]
  have hrew : (∑ x₁ : Ω₁, ∑ x₃ : Ω₃, couplingGlue γ₁ γ₂ (x₁, x₃) * h x₁ x₃) =
      ∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
        (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
          h x₁ x₃ := by
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    dsimp [couplingGlue]; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hrew]
  have hpt : (∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
      (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
        h x₁ x₃) ≤
      ∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
        (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
          (f x₁ x₂ + g x₂ x₃) :=
    Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => Finset.sum_le_sum (fun x₃ _ =>
      mul_le_mul_of_nonneg_left (htri x₁ x₂ x₃) (by
        split_ifs with hx
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (hγ₁.1 _) (hγ₂.1 _)) (hm_prob.1 x₂)))))
  have hsplit : (∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
      (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
        (f x₁ x₂ + g x₂ x₃)) =
      (∑ p : Ω₁ × Ω₂, γ₁ p * f p.1 p.2) + ∑ p : Ω₂ × Ω₃, γ₂ p * g p.1 p.2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
      by_cases hx : margRight γ₁ x₂ = 0
      · simp [hx, hm_zero_γ1 x₁ x₂ hx]
      · simp only [hx, ↓reduceIte]
        have h1 : (∑ x₃ : Ω₃, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂ * f x₁ x₂) =
            (γ₁ (x₁, x₂) * f x₁ x₂) * (∑ x₃ : Ω₃, γ₂ (x₂, x₃)) / margRight γ₁ x₂ := by
          have hpt3 : ∀ x₃ : Ω₃, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂ * f x₁ x₂ =
              ((γ₁ (x₁, x₂) * f x₁ x₂) / margRight γ₁ x₂) * γ₂ (x₂, x₃) := fun x₃ => by ring
          simp_rw [hpt3, ← Finset.mul_sum]; ring
        have hml2 : ∑ x₃ : Ω₃, γ₂ (x₂, x₃) = margRight γ₁ x₂ := by rw [hmatch]; rfl
        rw [h1, hml2, mul_div_cancel_right₀ _ hx]
    · rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₂ _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x₃ _ => ?_)
        by_cases hx : margRight γ₁ x₂ = 0
        · simp [hx, hm_zero_γ2 x₂ x₃ hx]
        · simp only [hx, ↓reduceIte]
          have h1 : (∑ x₁ : Ω₁, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂ * g x₂ x₃) =
              (∑ x₁ : Ω₁, γ₁ (x₁, x₂)) * (γ₂ (x₂, x₃) * g x₂ x₃) / margRight γ₁ x₂ := by
            have hpt1 : ∀ x₁ : Ω₁, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂ * g x₂ x₃ =
                γ₁ (x₁, x₂) * ((γ₂ (x₂, x₃) * g x₂ x₃) / margRight γ₁ x₂) := fun x₁ => by ring
            simp_rw [hpt1, ← Finset.sum_mul]; ring
          have hmr1 : ∑ x₁ : Ω₁, γ₁ (x₁, x₂) = margRight γ₁ x₂ := rfl
          rw [h1, hmr1, mul_comm (margRight γ₁ x₂), mul_div_cancel_right₀ _ hx])
  linarith

lemma qRole_lift_eq61_ensemble (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    {s : ℝ} (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    {Ω_id : Type*} [Fintype Ω_id] [DecidableEq Ω_id]
    (_toWord : Ω_id → Word (compilerParamsOf T D r0 rt).M0 b.1)
    (toMask : Ω_id → Fin b.1 → Bool)
    (γ_1role : Word (compilerParamsOf T D r0 rt).M0 b.1 × Ω_id → ℝ)
    (hγ_prob : IsProbDist γ_1role)
    (hγ_left : margLeft γ_1role =
      margLeft (fun xy => μ ((permTestMainEquivBuf (compilerParamsOf T D r0 rt) b.1).symm xy)))
    {κ_q : Type*} [Fintype κ_q] [Nonempty κ_q]
    (pQ : κ_q → ℝ) (hpQ : IsProbDist pQ)
    (projRole : κ_q → Fin (compilerParamsOf T D r0 rt).q → Ω_id)
    (hmarg_role : ∀ r : Fin (compilerParamsOf T D r0 rt).q, ∀ y : Ω_id,
      (∑ α : κ_q, if projRole α r = y then pQ α else 0) = margRight γ_1role y) :
    let P := compilerParamsOf T D r0 rt
    let eMB := permTestMainEquivBuf P b.1
    let px : Word P.M0 b.1 → ℝ := margLeft (fun xy => μ (eMB.symm xy))
    let pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ (eMB.symm xy)) x v else 0
    let Sbar : κ_q → Fin b.1 → ℝ := fun α i =>
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q, (if toMask (projRole α r) i then (1 : ℝ) else 0)
    let maskDiff1 : ℝ := ∑ xy : Word P.M0 b.1 × Ω_id, γ_1role xy *
      ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if toMask xy.2 i then (1 : ℝ) else 0)|
    (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      (Sbar α i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
        permTestH0 P * min (Sbar α i) (1 - Sbar α i))) ≤
      (shannonEntropy px - (b.1 : ℝ) * log2 (P.M0 : ℝ) + (b.1 : ℝ) * s) +
      (2 * (P.B : ℝ) + permTestH0 P) * maskDiff1 := by
  intro P eMB px pbuf Sbar maskDiff1
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  let K_bound : ℝ := (2 : ℝ) ^ ((b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s)
  have hK_pos : 0 < K_bound := Real.rpow_pos_of_pos (by norm_num) _
  have hlogK : log2 K_bound = (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s := by
    unfold log2 K_bound; rw [Real.log_rpow (by norm_num)]; field [log_two_pos.ne']
  have hcond_p := condRightDist_props hγ_prob
  let nu : Unit → κ_q → Word P.M0 b.1 → ℝ := fun _ α x =>
    (1 / (P.q : ℝ)) * ∑ r : Fin P.q, condRightDist γ_1role (projRole α r) x
  have hnu_prob : ∀ (_ : Unit) (α : κ_q), IsProbDist (nu Unit.unit α) := fun _ α => by
    refine ⟨fun x => mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ =>
      (hcond_p.1 _).1 x)), ?_⟩
    dsimp [nu]; rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun r _ => (hcond_p.1 (projRole α r)).2),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hqR.ne'
  have hmean : ∀ (_ : Unit) (x : Word P.M0 b.1),
      ∑ α : κ_q, pQ α * nu Unit.unit α x = px x := by
    intro _ x; dsimp [nu]
    have hpt0 : ∀ α : κ_q, pQ α * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        condRightDist γ_1role (projRole α r) x) =
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q, pQ α * condRightDist γ_1role (projRole α r) x :=
      fun α => by rw [mul_left_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun α _ => hpt0 α), ← Finset.mul_sum, Finset.sum_comm]
    have hrole : ∀ r : Fin P.q, (∑ α : κ_q, pQ α * condRightDist γ_1role (projRole α r) x) =
        px x := by
      intro r
      have hsplit : (∑ α : κ_q, pQ α * condRightDist γ_1role (projRole α r) x) =
          ∑ y : Ω_id, (∑ α : κ_q, if projRole α r = y then pQ α else 0) *
            condRightDist γ_1role y x := by
        have hpt : ∀ α : κ_q, pQ α * condRightDist γ_1role (projRole α r) x =
            ∑ y : Ω_id, (if projRole α r = y then pQ α else 0) * condRightDist γ_1role y x :=
          fun α => by
            rw [Finset.sum_eq_single (projRole α r)]
            · simp
            · intro y _ hy; simp [hy.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
      rw [hsplit]
      rw [Finset.sum_congr rfl (fun y _ =>
        congrArg (· * condRightDist γ_1role y x) (hmarg_role r y))]
      rw [hcond_p.2 x, hγ_left]
    rw [Finset.sum_congr rfl (fun r _ => hrole r), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hqR.ne', one_mul]
  have heq61 := permTest_eq_6_1_ensemble T hD0 hD1 hr0 hrt1 hrt2 b (ι := Unit)
    (fun _ => (1 : ℝ)) ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ)
    (fun _ => l) (fun _ => hl) (fun _ => κ_q) (fun _ => pQ) (fun _ => hpQ) nu hnu_prob
    hmean (D_lim := (D : ℝ)) (K_bound := K_bound) hK_pos
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul]; exact hcost)
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul, hlogK]; exact hs_eq.symm.le)
  dsimp only at heq61
  have heq61_m := heq61.2.2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hlogK, sub_self, mul_zero,
    add_zero] at heq61_m
  have hgc_nn : 0 ≤ ∑ x : Word P.M0 b.1, px x * ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
      shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x)) := heq61.1 Unit.unit
  have hgb_nn : 0 ≤ ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i) :=
    heq61.2.1 Unit.unit
  have heq61_pure : (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      ((∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) *
        (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu Unit.unit α x else 0) -
          permTestCmain P) +
       permTestH0 P * min (∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i))
         (1 - ∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)))) ≤
      shannonEntropy px - (b.1 : ℝ) * log2 (P.M0 : ℝ) + (b.1 : ℝ) * s := by
    have hrew : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s - (b.1 : ℝ) * (rt : ℝ) = (b.1 : ℝ) *
        s := by ring
    linarith [hrew]
  have hm_rew : ∀ α i m, (∑ x : Word P.M0 b.1, if x i = m then nu Unit.unit α x else 0) =
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projRole α r) x * (if x i = m then (1 : ℝ) else 0) := fun α i m => by
    have hpt : ∀ x : Word P.M0 b.1,
        (if x i = m then nu Unit.unit α x else 0) =
        ∑ r : Fin P.q, (1 / (P.q : ℝ)) *
          (condRightDist γ_1role (projRole α r) x * (if x i = m then (1 : ℝ) else 0)) := by
      intro x; dsimp [nu]
      by_cases hx : x i = m
      · simp only [hx, ↓reduceIte, mul_one, Finset.mul_sum]
      · simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
  have hCm := permTestCmain_bounds P
  have hmin_half : ∀ x y : ℝ, min y (1 - y) ≤ min x (1 - x) + |x - y| := fun x y => by
    have h1 : x - y ≤ |x - y| := le_abs_self _
    have h2 : -(x - y) ≤ |x - y| := neg_le_abs _
    rw [← min_add_add_right]
    exact le_min (le_trans (min_le_left _ _) (by linarith))
      (le_trans (min_le_right _ _) (by linarith))
  have hmin_lip : ∀ a b' : ℝ, |min a (1 - a) - min b' (1 - b')| ≤ |a - b'| := fun a b' => by
    rw [abs_le]
    have h1 := hmin_half a b'
    have h2 := hmin_half b' a
    rw [abs_sub_comm] at h2
    constructor <;> linarith
  have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
  have hpt_swap : ∀ α i,
      Sbar α i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
        permTestH0 P * min (Sbar α i) (1 - Sbar α i) ≤
      (∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) *
        (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu Unit.unit α x else 0) -
          permTestCmain P) +
       permTestH0 P * min (∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i))
         (1 - ∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) +
      (2 * (P.B : ℝ) + permTestH0 P) *
        |(∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i| := by
    intro α i
    have hmar_prob : IsProbDist (fun m : Fin P.M0 => ∑ x : Word P.M0 b.1,
        if x i = m then nu Unit.unit α x else 0) :=
      marginal_isProbDist (hnu_prob Unit.unit α) i
    have hg_bnd := mainG_bounds T P hm hn hr hmar_prob
    have hg_abs : |mainG T P (fun m => ∑ x : Word P.M0 b.1,
        if x i = m then nu Unit.unit α x else 0) - permTestCmain P| ≤ 2 * (P.B : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hrew_m : (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projRole α r) x * (if x i = m then (1 : ℝ) else 0)) =
        (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu Unit.unit α x else 0) := by
      ext m; exact (hm_rew α i m).symm
    rw [hrew_m]
    let t1 := ∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)
    let t2 := Sbar α i
    let g_diff := mainG T P (fun m => ∑ x : Word P.M0 b.1,
      if x i = m then nu Unit.unit α x else 0) - permTestCmain P
    have hdiff1 : t2 * g_diff - t1 * g_diff ≤ 2 * (P.B : ℝ) * |t1 - t2| := by
      have h1 : t2 * g_diff - t1 * g_diff = (t2 - t1) * g_diff := by ring
      rw [h1]
      exact le_trans (le_abs_self _) (by
        rw [abs_mul, abs_sub_comm, mul_comm]
        exact mul_le_mul hg_abs le_rfl (abs_nonneg _) (by positivity))
    have hdiff2 : permTestH0 P * min t2 (1 - t2) - permTestH0 P * min t1 (1 - t1) ≤
        permTestH0 P * |t1 - t2| := by
      have h1 : permTestH0 P * min t2 (1 - t2) - permTestH0 P * min t1 (1 - t1) =
          permTestH0 P * (min t2 (1 - t2) - min t1 (1 - t1)) := by ring
      rw [h1]
      have h2 := hmin_lip t1 t2
      nlinarith [show min t2 (1 - t2) - min t1 (1 - t1) ≤ |min t1 (1 - t1) - min t2 (1 - t2)|
        from by rw [abs_sub_comm]; exact le_abs_self _]
    linarith
  have hmask_sum : (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      |(∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i|) ≤
      maskDiff1 := by
    have hpt_abs : ∀ α i,
        |(∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i| ≤
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projRole α r) x *
            |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)| := by
      intro α i
      have hdiff_eq : (∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) -
          Sbar α i = (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projRole α r) x *
              (permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)) := by
        dsimp [nu, Sbar]
        have hinner : ∀ r : Fin P.q, (∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
            (if toMask (projRole α r) i then (1 : ℝ) else 0)) =
            (if toMask (projRole α r) i then (1 : ℝ) else 0) := fun r => by
          rw [← Finset.sum_mul, (hcond_p.1 _).2, one_mul]
        have hrhs : (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projRole α r) x *
              (permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)) =
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
              condRightDist γ_1role (projRole α r) x * permTestTheta P (pbuf x i)) -
            (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if toMask (projRole α r) i then (1 : ℝ) else 0) := by
          have hinner_sub : ∀ r : Fin P.q, (∑ x : Word P.M0 b.1,
              condRightDist γ_1role (projRole α r) x *
                (permTestTheta P (pbuf x i) -
                  (if toMask (projRole α r) i then (1 : ℝ) else 0))) =
              (∑ x : Word P.M0 b.1,
                condRightDist γ_1role (projRole α r) x * permTestTheta P (pbuf x i)) -
                (if toMask (projRole α r) i then (1 : ℝ) else 0) := fun r => by
            have hsub : ∀ x : Word P.M0 b.1,
                condRightDist γ_1role (projRole α r) x *
                  (permTestTheta P (pbuf x i) -
                    (if toMask (projRole α r) i then (1 : ℝ) else 0)) =
                condRightDist γ_1role (projRole α r) x * permTestTheta P (pbuf x i) -
                  condRightDist γ_1role (projRole α r) x *
                    (if toMask (projRole α r) i then (1 : ℝ) else 0) := fun x => mul_sub _ _ _
            rw [Finset.sum_congr rfl (fun x _ => hsub x), Finset.sum_sub_distrib, hinner r]
          rw [Finset.sum_congr rfl (fun r _ => hinner_sub r), Finset.sum_sub_distrib, mul_sub]
        rw [hrhs]
        refine congrArg₂ (· - ·) ?_ rfl
        have hlhs_pt : ∀ x : Word P.M0 b.1,
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q, condRightDist γ_1role (projRole α r) x) *
              permTestTheta P (pbuf x i) =
            ∑ r : Fin P.q, (1 / (P.q : ℝ)) *
              (condRightDist γ_1role (projRole α r) x * permTestTheta P (pbuf x i)) := fun x => by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun r _ => mul_assoc _ _ _)
        rw [Finset.sum_congr rfl (fun x _ => hlhs_pt x), Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
      rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hqR)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun r _ =>
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => by
          rw [abs_mul, abs_of_nonneg ((hcond_p.1 _).1 x)]))))
    calc
      ∑ α : κ_q, pQ α * ∑ i : Fin b.1,
          |(∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i|
          ≤ ∑ α : κ_q, pQ α * ∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
                |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)| :=
            Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun i _ => hpt_abs α i)) (hpQ.1 α))
      _ = (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : κ_q, pQ α *
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x * ∑ i : Fin b.1,
              |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)| := by
            have hswap_α : ∀ α : κ_q, (∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
                  |permTestTheta P (pbuf x i) -
                    (if toMask (projRole α r) i then (1 : ℝ) else 0)|) =
                (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
                  condRightDist γ_1role (projRole α r) x * ∑ i : Fin b.1,
                    |permTestTheta P (pbuf x i) -
                      (if toMask (projRole α r) i then (1 : ℝ) else 0)| := fun α => by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
            simp_rw [hswap_α, mul_left_comm (pQ _), ← Finset.mul_sum]
            congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = maskDiff1 := by
            have hrole : ∀ r : Fin P.q, (∑ α : κ_q, pQ α * ∑ x : Word P.M0 b.1,
                condRightDist γ_1role (projRole α r) x * ∑ i : Fin b.1,
                  |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)|) =
                maskDiff1 := by
              intro r
              have hsplit : (∑ α : κ_q, pQ α * ∑ x : Word P.M0 b.1,
                  condRightDist γ_1role (projRole α r) x * ∑ i : Fin b.1,
                    |permTestTheta P (pbuf x i) -
                      (if toMask (projRole α r) i then (1 : ℝ) else 0)|) =
                  ∑ y : Ω_id, (∑ α : κ_q, if projRole α r = y then pQ α else 0) *
                    ∑ x : Word P.M0 b.1, condRightDist γ_1role y x * ∑ i : Fin b.1,
                      |permTestTheta P (pbuf x i) - (if toMask y i then (1 : ℝ) else 0)| := by
                have hpt : ∀ α : κ_q, (pQ α * ∑ x, condRightDist γ_1role (projRole α r) x *
                    ∑ i, |permTestTheta P (pbuf x i) -
                      (if toMask (projRole α r) i then (1 : ℝ) else 0)|) =
                    ∑ y : Ω_id, (if projRole α r = y then pQ α else 0) *
                      ∑ x, condRightDist γ_1role y x * ∑ i,
                        |permTestTheta P (pbuf x i) - (if toMask y i then (1 : ℝ) else 0)| :=
                  fun α => by
                    rw [Finset.sum_eq_single (projRole α r)]
                    · simp
                    · intro y _ hy; simp [hy.symm]
                    · intro h; exact (h (Finset.mem_univ _)).elim
                rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
                refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
              rw [hsplit]; simp_rw [hmarg_role r]; dsimp [maskDiff1]
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl (fun y _ => ?_); rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hy : margRight γ_1role y = 0
              · have h0 : γ_1role (x, y) = 0 := by
                  have hsum : ∑ x', γ_1role (x', y) = margRight γ_1role y := rfl
                  rw [hy] at hsum
                  exact le_antisymm (le_trans (Finset.single_le_sum (fun x' _ => hγ_prob.1 (x', y))
                    (Finset.mem_univ x)) hsum.le) (hγ_prob.1 (x, y))
                rw [hy, zero_mul, h0, zero_mul]
              · simp only [condRightDist, hy, ↓reduceIte]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
            simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              one_div_mul_cancel hqR.ne', one_mul]
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset κ_q)) (fun α _ =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.1))) (fun i _ => hpt_swap α i))
      (hpQ.1 α))
  have hrhs_pull : (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      ((∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) *
        (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu Unit.unit α x else 0) -
          permTestCmain P) +
       permTestH0 P * min (∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i))
         (1 - ∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) +
       (2 * (P.B : ℝ) + permTestH0 P) *
         |(∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i|)) =
      (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu Unit.unit α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i))
           (1 - ∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)))) +
      (2 * (P.B : ℝ) + permTestH0 P) * ∑ α : κ_q, pQ α * ∑ i : Fin b.1,
        |(∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i| := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    congr 1; simp_rw [← Finset.mul_sum, mul_left_comm (pQ _)]; rw [← Finset.mul_sum]
  rw [hrhs_pull] at hsum_all
  have h_bound_add : (2 * (P.B : ℝ) + permTestH0 P) * ∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      |(∑ x : Word P.M0 b.1, nu Unit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i| ≤
      (2 * (P.B : ℝ) + permTestH0 P) * maskDiff1 :=
    mul_le_mul_of_nonneg_left hmask_sum (by positivity)
  linarith

structure ForcedCenterModel (T : PermTest) (P : CompilerParams) (n_len : ℕ) where
  Seed : Type
  [fintypeSeed : Fintype Seed]
  [nonemptySeed : Nonempty Seed]
  pSeed : Seed → ℝ
  hpSeed : IsProbDist pSeed
  C : (Fin n_len → Fin 4 → Fin P.q) → Seed → Fin n_len → Fin P.lSig → Fin P.q

attribute [instance] ForcedCenterModel.fintypeSeed ForcedCenterModel.nonemptySeed

def IsValidProbeRawJoint (P : CompilerParams) (n_len : ℕ)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ) : Prop :=
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  IsProbDist J ∧
  (∀ (r : Fin P.q) (R : Fin n_len → Fin 4 → Fin P.q),
    (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, if Rq r = R then J Rq else 0) =
      1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) ∧
  (∀ Rq, J Rq ≠ 0 → ∀ (i : Fin n_len) (s : Fin 4),
    isPureTuple P.q hq (fun r => Rq r i s) = true ∨
    isLatinTuple P.q (fun r => Rq r i s) = true)

noncomputable def probeEq44LHS (T : PermTest) (P : CompilerParams) (n_len : ℕ)
    (M : ForcedCenterModel T P n_len)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ) : ℝ :=
  ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
    ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
      ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))

abbrev QRoleSeedRaw (P : CompilerParams) (b : ℕ+) : Type :=
  (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q

private abbrev QRolePermSpace (P : CompilerParams) (b : ℕ+) : Type :=
  Fin b.1 → Fin 4 → Equiv.Perm (Fin P.q)

abbrev QRolePosChoice (P : CompilerParams) : Type :=
  ProbeNoiseSpace P × (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)

private abbrev QRoleKappaAll (P : CompilerParams) (b : ℕ+) : Type :=
  QRolePermSpace P b × (Fin P.q → QRoleSeedRaw P b) × (Fin b.1 → QRolePosChoice P)

@[instance_reducible]
private noncomputable def fintypeQRolePermSpace (P : CompilerParams) (b : ℕ+) :
    Fintype (QRolePermSpace P b) := by
  classical
  exact inferInstance

@[instance_reducible]
noncomputable def fintypeQRoleSeedRaw (P : CompilerParams) (b : ℕ+) :
    Fintype (QRoleSeedRaw P b) := by
  classical
  exact inferInstance

@[instance_reducible]
noncomputable def fintypeQRolePosChoice (P : CompilerParams) :
    Fintype (QRolePosChoice P) := by
  classical
  exact inferInstance

private lemma fintype_sum_inst_congr {α : Type*} (inst1 inst2 : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α inst1) f =
      @Finset.sum α ℝ _ (@Finset.univ α inst2) f :=
  Finset.sum_congr (Finset.ext fun _ => ⟨fun _ => @Finset.mem_univ _ inst2 _,
    fun _ => @Finset.mem_univ _ inst1 _⟩) (fun _ _ => rfl)

private lemma isProbDist_fintype_congr {α : Type*} (inst1 inst2 : Fintype α) {p : α → ℝ}
    (hp : @IsProbDist α inst1 p) : @IsProbDist α inst2 p :=
  ⟨hp.1, (fintype_sum_inst_congr inst2 inst1 p).trans hp.2⟩

private lemma ite_true_eq {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by
  simp [h]

private lemma ite_false_eq {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

private lemma mainBayesLoss_le_mainG (T : PermTest) (P : CompilerParams)
    (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (p_main : Fin P.M0 → ℝ) :
    mainBayesLoss T P qIdx p_main ≤ mainG T P p_main := by
  unfold mainG; exact Finset.le_sup' (fun q' => mainBayesLoss T P q' p_main) (Finset.mem_univ qIdx)

private lemma qRole_perm_pair (q : ℕ) (hq : 2 ≤ q) (b : ℕ+)
    (r0 r1 : Fin q) (hne01 : r0 ≠ r1) (x x' : Fin (b.1 * 4) → Fin q) :
    (∑ π : Fin b.1 → Fin 4 → Equiv.Perm (Fin q),
      (1 / ((Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) : ℕ) : ℝ)) *
      (if (fun i s => (π i s) r0) = (rawSlotFlatEquiv q b.1).symm x ∧
          (fun i s => (π i s) r1) = (rawSlotFlatEquiv q b.1).symm x' then (1 : ℝ) else 0)) =
    (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
      ∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0 := by
  classical
  let PermSpace := Fin b.1 → Fin 4 → Equiv.Perm (Fin q)
  let ePermFlat : (Fin (b.1 * 4) → Equiv.Perm (Fin q)) ≃ PermSpace :=
    { toFun := fun g i s => g ⟨i.1 * 4 + s.1, by
        calc
          i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
          _ = (i.1 + 1) * 4 := by ring
          _ ≤ b.1 * 4 := Nat.mul_le_mul_right _ i.2⟩
      invFun := fun π k => π ⟨k.1 / 4,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
        ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
      left_inv := fun g => by
        ext k z; dsimp only
        have hk : (⟨(k.1 / 4) * 4 + k.1 % 4, by
            have h := Nat.div_add_mod k.1 4
            rw [mul_comm] at h; omega⟩ : Fin (b.1 * 4)) = k := by
          ext; have h := Nat.div_add_mod k.1 4; rw [mul_comm] at h; exact h
        rw [hk]
      right_inv := fun π => by
        ext i s z; dsimp only
        have h1 : (⟨(i.1 * 4 + s.1) / 4, by
            calc
              (i.1 * 4 + s.1) / 4 = i.1 := by
                rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
                  Nat.div_eq_of_lt s.2, zero_add]
              _ < b.1 := i.2⟩ : Fin b.1) = i := by
          ext; dsimp only
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
            Nat.div_eq_of_lt s.2, zero_add]
        have h2 : (⟨(i.1 * 4 + s.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s := by
          ext; dsimp only
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        rw [h1, h2] }
  rw [← Fintype.sum_equiv ePermFlat _ _ (fun _ => rfl)]
  have hc_eq : (Fintype.card PermSpace : ℝ) =
      ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) ^ (b.1 * 4) := by
    have h1 : Fintype.card PermSpace = (Fintype.card (Equiv.Perm (Fin q))) ^ (b.1 * 4) := by
      simp [PermSpace, ← pow_mul, mul_comm]
    rw [h1, Nat.cast_pow]
  have hiff : ∀ g : Fin (b.1 * 4) → Equiv.Perm (Fin q),
      ((fun i s => ePermFlat g i s r0) = (rawSlotFlatEquiv q b.1).symm x ∧
       (fun i s => ePermFlat g i s r1) = (rawSlotFlatEquiv q b.1).symm x') ↔
      (∀ k : Fin (b.1 * 4), g k r0 = x k ∧ g k r1 = x' k) := fun g => by
    constructor <;> intro h
    · intro k
      have h0 := congrFun (congrFun h.1 ⟨k.1 / 4,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩)
        ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
      have h1 := congrFun (congrFun h.2 ⟨k.1 / 4,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩)
        ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
      dsimp [ePermFlat, rawSlotFlatEquiv] at h0 h1
      have hk : (⟨(k.1 / 4) * 4 + k.1 % 4, by
          have := Nat.div_add_mod k.1 4; omega⟩ : Fin (b.1 * 4)) = k := by
        ext; have h := Nat.div_add_mod k.1 4; rw [mul_comm] at h; exact h
      rw [hk] at h0 h1; exact ⟨h0, h1⟩
    · constructor <;> funext i s
      · exact (h _).1
      · exact (h _).2
  have hprod_g : ∀ g : Fin (b.1 * 4) → Equiv.Perm (Fin q),
      (1 / ((Fintype.card PermSpace : ℕ) : ℝ)) *
        (if (fun i s => ePermFlat g i s r0) = (rawSlotFlatEquiv q b.1).symm x ∧
            (fun i s => ePermFlat g i s r1) = (rawSlotFlatEquiv q b.1).symm x'
         then (1 : ℝ) else 0) =
      ∏ k : Fin (b.1 * 4),
        if g k r0 = x k ∧ g k r1 = x' k then
          1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0 := fun g => by
    have hiff_g := hiff g
    by_cases hg : ∀ k, g k r0 = x k ∧ g k r1 = x' k
    · have hg' : (fun i s => ePermFlat g i s r0) = (rawSlotFlatEquiv q b.1).symm x ∧
          (fun i s => ePermFlat g i s r1) = (rawSlotFlatEquiv q b.1).symm x' := hiff_g.mpr hg
      simp only [hg', hg, and_self, ↓reduceIte, mul_one, Finset.prod_const, Finset.card_fin,
        hc_eq, one_div_pow]
    · have hg' : ¬ ((fun i s => ePermFlat g i s r0) = (rawSlotFlatEquiv q b.1).symm x ∧
          (fun i s => ePermFlat g i s r1) = (rawSlotFlatEquiv q b.1).symm x') :=
        fun h => hg (hiff_g.mp h)
      simp only [hg', ↓reduceIte, mul_zero]
      have hex : ∃ k0, ¬ (g k0 r0 = x k0 ∧ g k0 r1 = x' k0) := by
        by_contra hall; apply hg; intro k; by_contra hne; exact hall ⟨k, hne⟩
      obtain ⟨k0, hk0⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])).symm
  have hps := (Fintype.prod_sum (fun k (σ : Equiv.Perm (Fin q)) =>
    if σ r0 = x k ∧ σ r1 = x' k then
      1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0)).symm
  rw [Finset.sum_congr rfl (fun g _ => hprod_g g), hps]
  have hpt : ∀ k : Fin (b.1 * 4),
      (∑ σ : Equiv.Perm (Fin q), if σ r0 = x k ∧ σ r1 = x' k then
        1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
      (1 / (q : ℝ)) * (if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) := fun k => by
    rw [perm_two_coord_offdiag hq r0 r1 hne01 (x k) (x' k)]
    split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, one_div,
    inv_pow, ← zpow_natCast, ← zpow_neg]

private lemma qRole_perm_unif (q : ℕ) (hq : 0 < q) (r x : Fin q) :
    (∑ π : Equiv.Perm (Fin q), if π r = x then
      1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) = 1 / (q : ℝ) := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hconst : ∀ y : Fin q, (∑ π : Equiv.Perm (Fin q), if π r = y then (1 : ℝ) else 0) =
      ∑ π : Equiv.Perm (Fin q), if π r = x then (1 : ℝ) else 0 := fun y => by
    let eSwap : Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin q) :=
      { toFun := fun π => π.trans (Equiv.swap y x)
        invFun := fun π => π.trans (Equiv.swap y x)
        left_inv := fun π => by ext z; simp
        right_inv := fun π => by ext z; simp }
    rw [Fintype.sum_equiv eSwap (fun π => if π r = y then (1 : ℝ) else 0)
      (fun π => if π r = x then (1 : ℝ) else 0) (fun π => by
        have h : (eSwap π r = x) ↔ (π r = y) := by
          dsimp [eSwap]; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
        simp only [h])]
  have hsum1 : (∑ y : Fin q, ∑ π : Equiv.Perm (Fin q),
      if π r = y then (1 : ℝ) else 0) = (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
    rw [Finset.sum_comm]; simp
  rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul] at hsum1
  have hc_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)
  have hrew : (∑ π : Equiv.Perm (Fin q), if π r = x then
      1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
      (∑ π : Equiv.Perm (Fin q), if π r = x then (1 : ℝ) else 0) /
        (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
    rw [finset_sum_div]; refine Finset.sum_congr rfl (fun π _ => by split_ifs <;> simp)
  rw [hrew, div_eq_div_iff hc_pos.ne' hqR.ne', one_mul, mul_comm]; exact hsum1

private lemma qRole_pi_perm_marginal (q : ℕ) (hq : 0 < q) (b : ℕ+) (r : Fin q)
    (R_id0 : Fin b.1 → Fin 4 → Fin q) :
    (∑ π : Fin b.1 → Fin 4 → Equiv.Perm (Fin q),
      if (fun i s => (π i s) r) = R_id0 then
        1 / ((Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
      1 / ((q ^ (b.1 * 4) : ℕ) : ℝ) := by
  classical
  let pPerm1 : Fin b.1 × Fin 4 → Equiv.Perm (Fin q) → ℝ := fun _ _ =>
    1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ)
  let ePerm : (Fin b.1 × Fin 4 → Equiv.Perm (Fin q)) ≃
      (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) := Equiv.curry _ _ _
  rw [← Fintype.sum_equiv ePerm _ _ (fun _ => rfl)]
  have hcard_eq : (∏ _k : Fin b.1 × Fin 4, ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ)) =
      ((Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) : ℕ) : ℝ) := by
    have h1 : Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) =
        (Fintype.card (Equiv.Perm (Fin q))) ^ (b.1 * 4) := by
      simp [← pow_mul, mul_comm]
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ← Nat.cast_pow]
  have hprod_p : ∀ g : Fin b.1 × Fin 4 → Equiv.Perm (Fin q),
      (1 / ((Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) : ℕ) : ℝ)) =
      ∏ k : Fin b.1 × Fin 4, pPerm1 k (g k) := fun g => by
    dsimp [pPerm1]; rw [Finset.prod_div_distrib, Finset.prod_const_one, hcard_eq]
  have hiff_g : ∀ g : Fin b.1 × Fin 4 → Equiv.Perm (Fin q),
      ((fun i s => (ePerm g i s) r) = R_id0) ↔
      (∀ k : Fin b.1 × Fin 4, g k r = R_id0 k.1 k.2) := fun g => by
    constructor <;> intro h
    · intro ⟨i, s⟩; exact congrFun (congrFun h i) s
    · funext i s; exact h (i, s)
  have hsum_g : (∑ g : Fin b.1 × Fin 4 → Equiv.Perm (Fin q),
      if (fun i s => (ePerm g i s) r) = R_id0 then
        1 / ((Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
      ∏ k : Fin b.1 × Fin 4, ∑ σ : Equiv.Perm (Fin q),
        if σ r = R_id0 k.1 k.2 then pPerm1 k σ else 0 := by
    have h1 : ∀ g, (if (fun i s => (ePerm g i s) r) = R_id0 then
          1 / ((Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
        ∏ k : Fin b.1 × Fin 4,
          if g k r = R_id0 k.1 k.2 then pPerm1 k (g k) else 0 := fun g => by
      by_cases hg : ∀ k, g k r = R_id0 k.1 k.2
      · have hL : (fun i s => (ePerm g i s) r) = R_id0 := (hiff_g g).mpr hg
        simp only [hL, ↓reduceIte, hprod_p g]
        exact (Finset.prod_congr rfl (fun k _ => by simp [hg k])).symm
      · have hL : (fun i s => (ePerm g i s) r) ≠ R_id0 := fun h => hg ((hiff_g g).mp h)
        simp only [hL, ↓reduceIte]
        have hex : ∃ k0, g k0 r ≠ R_id0 k0.1 k0.2 := by
          by_contra hall; apply hg; intro k; by_contra hne; exact hall ⟨k, hne⟩
        obtain ⟨k0, hk0⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])).symm
    rw [Finset.sum_congr rfl (fun g _ => h1 g)]
    exact (Fintype.prod_sum (fun k (σ : Equiv.Perm (Fin q)) =>
      if σ r = R_id0 k.1 k.2 then pPerm1 k σ else 0)).symm
  rw [hsum_g]
  have hfac_q : ∀ k : Fin b.1 × Fin 4, (∑ σ : Equiv.Perm (Fin q),
      if σ r = R_id0 k.1 k.2 then pPerm1 k σ else 0) = 1 / (q : ℝ) := fun k =>
    qRole_perm_unif q hq r (R_id0 k.1 k.2)
  rw [Finset.prod_congr rfl (fun k _ => hfac_q k), Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_div_pow, ← Nat.cast_pow]

lemma permTestH0_div_q_lower (P : CompilerParams) :
    2 * (P.B : ℝ) + 1 ≤ permTestH0 P / (P.q : ℝ) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  unfold permTestH0
  have hs0_ge : (2 ^ 14 : ℝ) * (P.q : ℝ) * (P.B : ℝ) ≤ (P.s0 : ℝ) := by
    exact_mod_cast (show 2 ^ 14 * P.q * P.B ≤ P.s0 from by unfold CompilerParams.s0; omega)
  have hB_ge : (100 : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast P.B_pos
  rw [le_div_iff₀ hqR, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  nlinarith

lemma permTestE0_lower (P : CompilerParams) :
    1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) + 4 * (2 * (P.B : ℝ) + permTestH0 P) +
      2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8) ≤ (permTestE0 P : ℝ) := by
  unfold permTestE0 permTestH0
  have hdm := Nat.div_add_mod P.s0 8
  have hml := Nat.mod_lt P.s0 (by norm_num : 0 < 8)
  have hs0_le : (P.s0 : ℝ) ≤ 8 * ((P.s0 / 8 : ℕ) : ℝ) + 8 := by
    exact_mod_cast (by omega : P.s0 ≤ 8 * (P.s0 / 8) + 8)
  have hB1 : (1 : ℝ) ≤ (P.B : ℝ) := by
    exact_mod_cast (show 1 ≤ P.B from by unfold CompilerParams.B; omega)
  have hq32R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast P.q_ge_32
  have hBq : (4 : ℝ) ≤ 2 * (P.B : ℝ) * (P.q : ℝ) := by nlinarith
  push_cast; nlinarith

private lemma qRole_anova_eta_eq (q : ℕ) (b : ℕ+)
    (S_mask : (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Bool)
    (pSeedRaw : ((Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q) → ℝ)
    (hpSeedRaw : IsProbDist pSeedRaw)
    (pPerm : (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) → ℝ)
    (i : Fin b.1) (r0 r1 : Fin q) (hne01 : r0 ≠ r1)
    (hperm_pair : ∀ x x' : Fin (b.1 * 4) → Fin q,
      (∑ π : Fin b.1 → Fin 4 → Equiv.Perm (Fin q), pPerm π *
        (if (fun i' s => (π i' s) r0) = (rawSlotFlatEquiv q b.1).symm x ∧
            (fun i' s => (π i' s) r1) = (rawSlotFlatEquiv q b.1).symm x' then (1 : ℝ) else 0)) =
      (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
        ∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0)
    (f_i : (Fin (b.1 * 4) → Fin q) →
      ((Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q) → ℝ)
    (hf_def : f_i = fun x s =>
      if S_mask (s ((rawSlotFlatEquiv q b.1).symm x)) i then (1 : ℝ) else 0) :
    (∑ x : Fin (b.1 * 4) → Fin q, ∑ x' : Fin (b.1 * 4) → Fin q,
      ∑ s : (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q,
      ∑ s' : (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q,
        (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
          (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
          pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) =
    ∑ π : Fin b.1 → Fin 4 → Equiv.Perm (Fin q), pPerm π *
      ∑ fs : Fin q → (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q,
        (∏ r, pSeedRaw (fs r)) *
          (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
              S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0) := by
  let PermSpace := Fin b.1 → Fin 4 → Equiv.Perm (Fin q)
  let SeedRaw := (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q
  let : Nonempty SeedRaw := ⟨id⟩
  have hsplit_fs : ∀ π : PermSpace,
      (∑ fs : Fin q → SeedRaw, (∏ r, pSeedRaw (fs r)) *
        (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
            S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0)) =
      ∑ s : SeedRaw, ∑ s' : SeedRaw, pSeedRaw s * pSeedRaw s' *
        (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
            S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0) := by
    intro π
    have hpt : ∀ fs : Fin q → SeedRaw,
        (∏ r, pSeedRaw (fs r)) *
          (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
              S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0) =
        ∑ s : SeedRaw, ∑ s' : SeedRaw,
          (if fs r0 = s ∧ fs r1 = s' then ∏ r, pSeedRaw (fs r) else 0) *
            (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
                S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0) := by
      intro fs
      rw [Finset.sum_eq_single (fs r0)]
      · rw [Finset.sum_eq_single (fs r1)]
        · simp
        · intro s' _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro s _ hne
        refine Finset.sum_eq_zero (fun s' _ => by simp [hne.symm])
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl (fun fs _ => hpt fs), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [← Finset.sum_mul]
    refine congrArg (· * _) ?_
    have hprod_split : ∀ fs : Fin q → SeedRaw,
        (if fs r0 = s ∧ fs r1 = s' then ∏ r, pSeedRaw (fs r) else 0) =
        ∏ r : Fin q, if r = r0 then (if fs r = s then pSeedRaw s else 0)
          else if r = r1 then (if fs r = s' then pSeedRaw s' else 0)
          else pSeedRaw (fs r) := fun fs => by
      by_cases h01 : fs r0 = s ∧ fs r1 = s'
      · rw [ite_true_eq _ _ h01]
        apply Finset.prod_congr rfl; intro r _
        by_cases h0 : r = r0
        · rw [ite_true_eq _ _ h0]; subst h0; rw [ite_true_eq _ _ h01.1, h01.1]
        · by_cases h1 : r = r1
          · rw [ite_false_eq _ _ h0, ite_true_eq _ _ h1]
            subst h1; rw [ite_true_eq _ _ h01.2, h01.2]
          · rw [ite_false_eq _ _ h0, ite_false_eq _ _ h1]
      · rw [ite_false_eq _ _ h01]
        by_cases h0 : fs r0 = s
        · have h1 : fs r1 ≠ s' := fun h => h01 ⟨h0, h⟩
          symm; refine Finset.prod_eq_zero (Finset.mem_univ r1) ?_
          simp [hne01.symm, h1]
        · symm; refine Finset.prod_eq_zero (Finset.mem_univ r0) ?_
          simp [h0]
    have hps := (Fintype.prod_sum (fun r (sr : SeedRaw) =>
      if r = r0 then (if sr = s then pSeedRaw s else 0)
      else if r = r1 then (if sr = s' then pSeedRaw s' else 0)
      else pSeedRaw sr)).symm
    rw [Finset.sum_congr rfl (fun fs _ => hprod_split fs), hps]
    have hfac : ∀ r : Fin q, (∑ sr : SeedRaw, if r = r0 then
        (if sr = s then pSeedRaw s else 0) else if r = r1 then
        (if sr = s' then pSeedRaw s' else 0) else pSeedRaw sr) =
        if r = r0 then pSeedRaw s else if r = r1 then pSeedRaw s' else 1 := fun r => by
      by_cases h0 : r = r0
      · simp only [h0, ite_true]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
      · by_cases h1 : r = r1
        · have hcond_L : ∀ sr : SeedRaw, (if r = r0 then (if sr = s then pSeedRaw s else 0)
              else if r = r1 then (if sr = s' then pSeedRaw s' else 0) else pSeedRaw sr) =
              (if sr = s' then pSeedRaw s' else 0) := fun sr => by
            rw [ite_false_eq _ _ h0, ite_true_eq _ _ h1]
          have hcond_R : (if r = r0 then pSeedRaw s else if r = r1 then pSeedRaw s' else 1) =
              pSeedRaw s' := by
            rw [ite_false_eq _ _ h0, ite_true_eq _ _ h1]
          rw [Finset.sum_congr rfl (fun sr _ => hcond_L sr), hcond_R, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true]
        · simp only [h0, h1, ite_false]
          exact hpSeedRaw.2
    simp_rw [hfac]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
    simp only [↓reduceIte]
    have hmem1 : r1 ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hne01.symm,
        Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase r0) _ hmem1]
    simp only [hne01.symm, ↓reduceIte]
    have hrest : ∏ r ∈ (Finset.univ.erase r0).erase r1,
        (if r = r0 then pSeedRaw s else if r = r1 then pSeedRaw s' else (1 : ℝ)) = 1 := by
      refine Finset.prod_eq_one (fun r hr => ?_)
      have hr1 := Finset.mem_erase.mp hr
      have hr0 := Finset.mem_erase.mp hr1.2
      simp [hr0.1, hr1.1]
    rw [hrest, mul_one]
  rw [Finset.sum_congr rfl (fun π _ => congrArg (pPerm π * ·) (hsplit_fs π))]
  have hswap_all : (∑ π : PermSpace, pPerm π * ∑ s : SeedRaw, ∑ s' : SeedRaw,
      pSeedRaw s * pSeedRaw s' *
        (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
            S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0)) =
      ∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ π : PermSpace, pPerm π *
        (pSeedRaw s * pSeedRaw s' *
          (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
              S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
  have hswap_s : (∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ π : PermSpace, pPerm π *
      (pSeedRaw s * pSeedRaw s' *
        (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
            S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0))) =
      ∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin q,
        ∑ x' : Fin (b.1 * 4) → Fin q,
        (∑ π : PermSpace, pPerm π *
          (if (fun i' s0 => (π i' s0) r0) = (rawSlotFlatEquiv q b.1).symm x ∧
              (fun i' s0 => (π i' s0) r1) = (rawSlotFlatEquiv q b.1).symm x'
           then (1 : ℝ) else 0)) *
          (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun s' _ => ?_))
    have hpt_π : ∀ π : PermSpace, pPerm π * (pSeedRaw s * pSeedRaw s' *
        (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
            S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0)) =
        ∑ x : Fin (b.1 * 4) → Fin q, ∑ x' : Fin (b.1 * 4) → Fin q,
          (pPerm π * (if (fun i' s0 => (π i' s0) r0) = (rawSlotFlatEquiv q b.1).symm x ∧
              (fun i' s0 => (π i' s0) r1) = (rawSlotFlatEquiv q b.1).symm x'
            then (1 : ℝ) else 0)) *
            (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) := by
      intro π
      let x0 := rawSlotFlatEquiv q b.1 (fun i' s0 => (π i' s0) r0)
      let x1 := rawSlotFlatEquiv q b.1 (fun i' s0 => (π i' s0) r1)
      rw [Finset.sum_eq_single x0]
      · rw [Finset.sum_eq_single x1]
        · rw [hf_def]
          cases hb1 : S_mask (s (fun i' s0 => (π i' s0) r0)) i <;>
              cases hb2 : S_mask (s' (fun i' s0 => (π i' s0) r1)) i <;>
            simp [x0, x1, hb1, hb2]
        · intro x' _ hne; have hne' : (fun i' s0 => (π i' s0) r1) ≠
            (rawSlotFlatEquiv q b.1).symm x' := fun h => hne (by
            have := congrArg (rawSlotFlatEquiv q b.1) h
            simpa [x1] using this.symm)
          simp [hne']
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro x _ hne
        refine Finset.sum_eq_zero (fun x' _ => ?_)
        have hne' : (fun i' s0 => (π i' s0) r0) ≠ (rawSlotFlatEquiv q b.1).symm x :=
          fun h => hne (by
            have := congrArg (rawSlotFlatEquiv q b.1) h
            simpa [x0] using this.symm)
        simp [hne']
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl (fun π _ => hpt_π π), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => (Finset.sum_mul _ _ _).symm)
  have hswap_out : (∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin q,
      ∑ x' : Fin (b.1 * 4) → Fin q,
        (∑ π : PermSpace, pPerm π *
          (if (fun i' s0 => (π i' s0) r0) = (rawSlotFlatEquiv q b.1).symm x ∧
              (fun i' s0 => (π i' s0) r1) = (rawSlotFlatEquiv q b.1).symm x'
           then (1 : ℝ) else 0)) *
          (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0))) =
      ∑ x : Fin (b.1 * 4) → Fin q, ∑ x' : Fin (b.1 * 4) → Fin q,
        ∑ s : SeedRaw, ∑ s' : SeedRaw,
        (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
          (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
          pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0) := by
    have hswap_out_rw : (∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin q,
        ∑ x' : Fin (b.1 * 4) → Fin q,
          (∑ π : PermSpace, pPerm π *
            (if (fun i' s0 => (π i' s0) r0) = (rawSlotFlatEquiv q b.1).symm x ∧
                (fun i' s0 => (π i' s0) r1) = (rawSlotFlatEquiv q b.1).symm x'
             then (1 : ℝ) else 0)) *
            (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0))) =
        ∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin q,
          ∑ x' : Fin (b.1 * 4) → Fin q,
          (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
            (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
            (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
          congrArg (· * _) (hperm_pair x x')
    rw [hswap_out_rw]
    have h1 : (∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin q,
        ∑ x' : Fin (b.1 * 4) → Fin q,
          (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
            (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
            (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0))) =
        ∑ s : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin q, ∑ s' : SeedRaw,
          ∑ x' : Fin (b.1 * 4) → Fin q,
          (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
            (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
            (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h2 : (∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x' : Fin (b.1 * 4) → Fin q,
        (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
          (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
          (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0))) =
        ∑ s : SeedRaw, ∑ x' : Fin (b.1 * 4) → Fin q, ∑ s' : SeedRaw,
          (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
            (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
            (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun s _ =>
      Finset.sum_congr rfl (fun s' _ => by ring)))
  rw [hswap_all, hswap_s, hswap_out]

private lemma qRole_anova_coord_bound (q : ℕ) (hq32 : 32 ≤ q) (b : ℕ+)
    (S_mask : (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Bool)
    (pRaw uRaw : (Fin b.1 → Fin 4 → Fin q) → ℝ)
    (pSeedRaw : ((Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q) → ℝ)
    (γRaw : (Fin b.1 → Fin 4 → Fin q) × (Fin b.1 → Fin 4 → Fin q) → ℝ)
    (pPerm : (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) → ℝ)
    (hpPerm_nn : ∀ π, 0 ≤ pPerm π)
    (hpPerm_eq : ∀ π, pPerm π =
      1 / ((Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin q)) : ℕ) : ℝ))
    (hraw_left : margLeft γRaw = pRaw)
    (hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Fin b.1 → Fin 4 → Fin q,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (hpSeedRaw : IsProbDist pSeedRaw)
    (huRaw_eq : ∀ R, uRaw R = 1 / ((q ^ (b.1 * 4) : ℕ) : ℝ))
    (huRaw_mr : uRaw = margRight γRaw)
    (hseed_marg : ∀ R_id R_tr : Fin b.1 → Fin 4 → Fin q,
      (∑ f : (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q,
        if f R_id = R_tr then pSeedRaw f else 0) = condRightDist γRaw R_id R_tr)
    (i : Fin b.1) (p_mask_i : ℝ)
    (hp_mask_i : p_mask_i =
      ∑ R : Fin b.1 → Fin 4 → Fin q, pRaw R * (if S_mask R i then (1 : ℝ) else 0)) :
    let PermSpace := Fin b.1 → Fin 4 → Equiv.Perm (Fin q)
    let SeedRaw := (Fin b.1 → Fin 4 → Fin q) → Fin b.1 → Fin 4 → Fin q
    p_mask_i * (1 - p_mask_i) ≤
      ∑ π : PermSpace, pPerm π * ∑ fs : Fin q → SeedRaw, (∏ r : Fin q, pSeedRaw (fs r)) *
        (if 0 < ((1 / (q : ℝ)) * ∑ r : Fin q,
            (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (q : ℝ)) * ∑ r : Fin q,
            (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0) := by
  intro PermSpace SeedRaw
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let : Nonempty SeedRaw := ⟨id⟩
  let r0 : Fin q := ⟨0, hq⟩
  let r1 : Fin q := ⟨1, by omega⟩
  have hne01 : r0 ≠ r1 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  have hq_pow_eq : ((q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ))) = 1 / ((q ^ (b.1 * 4) : ℕ) : ℝ) := by
    rw [zpow_neg, zpow_natCast, one_div, Nat.cast_pow]
  have hperm_pair : ∀ x x' : Fin (b.1 * 4) → Fin q,
      (∑ π : PermSpace, pPerm π *
        (if (fun i s => (π i s) r0) = (rawSlotFlatEquiv q b.1).symm x ∧
            (fun i s => (π i s) r1) = (rawSlotFlatEquiv q b.1).symm x' then (1 : ℝ) else 0)) =
      (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
        ∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0 := fun x x' => by
    rw [Finset.sum_congr rfl (fun π _ => by rw [hpPerm_eq π])]
    exact qRole_perm_pair q (by omega) b r0 r1 hne01 x x'
  let f_i : (Fin (b.1 * 4) → Fin q) → SeedRaw → ℝ := fun x s =>
    if S_mask (s ((rawSlotFlatEquiv q b.1).symm x)) i then (1 : ℝ) else 0
  have hf01 : ∀ x s, f_i x s = 0 ∨ f_i x s = 1 := fun x s => by
    dsimp [f_i]; split_ifs <;> simp
  have hba := boolean_anova_offdiag_corr hq32 hpSeedRaw f_i hf01
  have hp_eq : (∑ x : Fin (b.1 * 4) → Fin q, ∑ s : SeedRaw,
      (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) * pSeedRaw s * f_i x s) = p_mask_i := by
    rw [← Equiv.sum_comp (rawSlotFlatEquiv q b.1)]
    have h1 : ∀ R_id, (∑ s : SeedRaw, (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) * pSeedRaw s *
        f_i (rawSlotFlatEquiv q b.1 R_id) s) =
        uRaw R_id * ∑ R_tr, condRightDist γRaw R_id R_tr *
          (if S_mask R_tr i then (1 : ℝ) else 0) := fun R_id => by
      rw [hq_pow_eq]; dsimp [f_i]; rw [huRaw_eq]
      simp only [(rawSlotFlatEquiv q b.1).symm_apply_apply]
      have hpt_s : ∀ s : SeedRaw, uRaw R_id * pSeedRaw s *
          (if S_mask (s R_id) i then (1 : ℝ) else 0) =
          ∑ R_tr, (if s R_id = R_tr then pSeedRaw s else 0) *
            (uRaw R_id * (if S_mask R_tr i then (1 : ℝ) else 0)) := fun s => by
        rw [Finset.sum_eq_single (s R_id)]
        · simp only [↓reduceIte]; ring
        · intro R_tr _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hpt2 : (∑ s : SeedRaw, (1 / ((q ^ (b.1 * 4) : ℕ) : ℝ)) * pSeedRaw s *
          (if S_mask (s R_id) i then (1 : ℝ) else 0)) =
          ∑ s : SeedRaw, uRaw R_id * pSeedRaw s *
            (if S_mask (s R_id) i then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun s _ => by rw [huRaw_eq])
      rw [hpt2, Finset.sum_congr rfl (fun s _ => hpt_s s), Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun R_tr _ => by rw [← Finset.sum_mul, hseed_marg R_id R_tr])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun R_tr _ => by rw [huRaw_eq R_id]; ring)
    rw [Finset.sum_congr rfl (fun R_id _ => (h1 R_id).trans (Finset.mul_sum _ _ _))]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl (fun R_tr _ => ?_)) hp_mask_i.symm
    have hsum_R : (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) = pRaw R_tr := by
      rw [huRaw_mr, hcondRaw.2 R_tr, hraw_left]
    have hrew : (∑ R_id, uRaw R_id * (condRightDist γRaw R_id R_tr *
        (if S_mask R_tr i then (1 : ℝ) else 0))) =
        (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) *
          (if S_mask R_tr i then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun R_id _ => by ring)
    rw [hrew, hsum_R]
  have hη_eq : (∑ x : Fin (b.1 * 4) → Fin q, ∑ x' : Fin (b.1 * 4) → Fin q,
      ∑ s : SeedRaw, ∑ s' : SeedRaw, (q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
        (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
        pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) =
      ∑ π : PermSpace, pPerm π * ∑ fs : Fin q → SeedRaw, (∏ r, pSeedRaw (fs r)) *
        (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
            S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0) :=
    qRole_anova_eta_eq q b S_mask pSeedRaw hpSeedRaw pPerm i r0 r1 hne01 hperm_pair f_i rfl
  have hη_le_mix : (∑ π : PermSpace, pPerm π * ∑ fs : Fin q → SeedRaw, (∏ r, pSeedRaw (fs r)) *
      (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
          S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0)) ≤
      ∑ π : PermSpace, pPerm π * ∑ fs : Fin q → SeedRaw, (∏ r, pSeedRaw (fs r)) *
        (if 0 < ((1 / (q : ℝ)) * ∑ r : Fin q,
            (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (q : ℝ)) * ∑ r : Fin q,
            (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum (fun π _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun fs _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg (fun r _ => hpSeedRaw.1 _)))) (hpPerm_nn π))
    by_cases hneq : S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
        S_mask (fs r1 (fun i' s => (π i' s) r1)) i
    · have h_one : (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
          S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0) = 1 := by simp [hneq]
      rw [h_one]
      have hex_t : ∃ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true := by
        cases h0 : S_mask (fs r0 (fun i' s => (π i' s) r0)) i
        · exact ⟨r1, by
            cases h1 : S_mask (fs r1 (fun i' s => (π i' s) r1)) i
            · exact absurd (h0.trans h1.symm) hneq
            · rfl⟩
        · exact ⟨r0, h0⟩
      have hex_f : ∃ r, S_mask (fs r (fun i' s => (π i' s) r)) i = false := by
        cases h0 : S_mask (fs r0 (fun i' s => (π i' s) r0)) i
        · exact ⟨r0, h0⟩
        · exact ⟨r1, by
            cases h1 : S_mask (fs r1 (fun i' s => (π i' s) r1)) i
            · rfl
            · exact absurd (h0.trans h1.symm) hneq⟩
      obtain ⟨rt', hrt'⟩ := hex_t; obtain ⟨rf', hrf'⟩ := hex_f
      have hge1 : 1 / (q : ℝ) ≤ (1 / (q : ℝ)) * ∑ r : Fin q,
          if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0 := by
        have h1 : (1 : ℝ) ≤ ∑ r : Fin q,
            if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0 :=
          le_trans (by simp [hrt']) (Finset.single_le_sum
            (f := fun r : Fin q =>
              if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ rt'))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (q : ℝ))
        exact le_trans (by rw [mul_one]) h2
      have hlt1 : (1 / (q : ℝ)) * ∑ r : Fin q,
          (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0) < 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rf')]
        have hf0 : (if S_mask (fs rf' (fun i' s => (π i' s) rf')) i then (1 : ℝ) else 0) =
            0 := by
          simp [hrf']
        have hrest : ∑ r ∈ Finset.univ.erase rf',
            (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0) ≤
            (q : ℝ) - 1 := by
          calc
            _ ≤ ∑ _r ∈ Finset.univ.erase rf', (1 : ℝ) :=
              Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
            _ = ((q - 1 : ℕ) : ℝ) := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ rf')]
            _ = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
        have hqinv : (1 / (q : ℝ)) * ((q : ℝ) - 1) = 1 - 1 / (q : ℝ) := by
          field [hqR.ne']
        have hpos_q : (0 : ℝ) < 1 / (q : ℝ) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hrest hpos_q.le
        rw [hf0, zero_add]
        linarith only [h2, hqinv, hpos_q]
      have hgt0 : 0 < (1 / (q : ℝ)) * ∑ r : Fin q,
          (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0) :=
        lt_of_lt_of_le (by positivity) hge1
      simp only [hgt0, hlt1, and_self, ↓reduceIte]
      exact le_rfl
    · simp only [hneq, ↓reduceIte]
      split_ifs <;> norm_num
  rw [hp_eq, hη_eq] at hba
  exact le_trans hba hη_le_mix

private lemma qRole_posChoice_sum_prod (P : CompilerParams) [Fintype (QRolePosChoice P)]
    (g : QRolePosChoice P → ℝ) :
    (∑ pc : QRolePosChoice P, g pc) =
      ∑ η : ProbeNoiseSpace P, ∑ fr : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
        g (η, fr) := by
  classical
  have heq := fintype_sum_inst_congr (α := QRolePosChoice P) inferInstance
    (@instFintypeProd (ProbeNoiseSpace P)
      (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag) inferInstance inferInstance) g
  exact heq.trans (Fintype.sum_prod_type g)

lemma qRole_pi_eval_expectation {b : ℕ+} {α : Type*} [Fintype α]
    (w : Fin b.1 → α → ℝ) (hw : ∀ j, IsProbDist (w j)) (i : Fin b.1) (g : α → ℝ) :
    (∑ pv : Fin b.1 → α, (∏ j : Fin b.1, w j (pv j)) * g (pv i)) = ∑ a : α, w i a * g a := by
  classical
  have hm : ∀ a0 : α, (∑ pv : Fin b.1 → α, if pv i = a0 then ∏ j, w j (pv j) else 0) =
      w i a0 := fun a0 =>
    (Finset.sum_congr (by congr 1) (fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))).trans
      (prod_pi_eval_marginal (fun _ => α) w hw i a0)
  have hpt : ∀ pv : Fin b.1 → α, (∏ j : Fin b.1, w j (pv j)) * g (pv i) =
      ∑ a0 : α, (if pv i = a0 then ∏ j, w j (pv j) else 0) * g a0 := fun pv => by
    rw [Finset.sum_eq_single (pv i)]
    · simp
    · intro a0 _ hne; simp [hne.symm]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl (fun pv _ => hpt pv), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a0 _ => by rw [← Finset.sum_mul, hm a0])

lemma qRole_posChoice_sum_freeDef (P : CompilerParams)
    [Fintype (QRolePosChoice P)]
    (freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
    (posProb_i : QRolePosChoice P → ℝ)
    (hpos_eq : ∀ η, posProb_i (η, freeDef) = probeNoiseProb P η)
    (hpos_ne : ∀ η fr, fr ≠ freeDef → posProb_i (η, fr) = 0)
    (g : ProbeNoiseSpace P → ℝ) :
    (∑ pc : QRolePosChoice P, posProb_i pc * g pc.1) =
      ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * g η := by
  classical
  rw [qRole_posChoice_sum_prod P (fun pc => posProb_i pc * g pc.1)]
  refine Finset.sum_congr rfl (fun η _ => ?_)
  rw [Finset.sum_eq_single freeDef]
  · rw [hpos_eq η]
  · intro fr _ hne; rw [hpos_ne η fr hne, zero_mul]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

lemma qRole_pi_ite_eq_prod {b : ℕ+} {α β : Type*} [Fintype α] [DecidableEq β]
    (single : Fin b.1 → α → β) (w : Fin b.1 → α → ℝ) (y0 : Fin b.1 → β) :
    (∑ pv : Fin b.1 → α, if (fun i => single i (pv i)) = y0 then ∏ i, w i (pv i) else 0) =
    ∏ i : Fin b.1, ∑ a : α, if single i a = y0 i then w i a else 0 := by
  classical
  have h1 : ∀ pv : Fin b.1 → α,
      (if (fun i => single i (pv i)) = y0 then ∏ i, w i (pv i) else 0) =
      ∏ i : Fin b.1, (if single i (pv i) = y0 i then w i (pv i) else 0) := fun pv => by
    by_cases he : (fun i => single i (pv i)) = y0
    · have hi : ∀ i, single i (pv i) = y0 i := fun i => congrFun he i
      simp only [he, ↓reduceIte]; exact Finset.prod_congr rfl (fun i _ => by simp [hi i])
    · simp only [he, ↓reduceIte]
      have hex : ∃ i0, single i0 (pv i0) ≠ y0 i0 := by
        by_contra hall; apply he; funext i; by_contra hne; exact hall ⟨i, hne⟩
      obtain ⟨i0, hi0⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])).symm
  rw [Finset.sum_congr rfl (fun pv _ => h1 pv)]
  exact (Fintype.prod_sum (fun i a => if single i a = y0 i then w i a else 0)).symm

lemma qRole_pos_cond_marg_isProbDist (P : CompilerParams) (b : ℕ+)
    (hqR : (0 : ℝ) < (P.q : ℝ)) (condDist : Fin P.q → Word P.M0 b.1 → ℝ)
    (hcond : ∀ r, IsProbDist (condDist r)) (i : Fin b.1) :
    IsProbDist (fun m : Fin P.M0 => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condDist r x * (if x i = m then (1 : ℝ) else 0)) := by
  refine ⟨fun m => mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ =>
    Finset.sum_nonneg (fun x _ => mul_nonneg ((hcond r).1 x) (by split_ifs <;> norm_num)))), ?_⟩
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hr1 : ∀ r, (∑ m : Fin P.M0, ∑ x : Word P.M0 b.1,
      condDist r x * (if x i = m then (1 : ℝ) else 0)) = 1 := by
    intro r; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte, mul_one]
    exact (hcond r).2
  simp_rw [hr1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hqR.ne'

lemma qRole_probe_main_ge (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hqR : (0 : ℝ) < (P.q : ℝ))
    (b : ℕ+) (i : Fin b.1)
    (xs : Fin P.q → Fin P.M0) (hval : isValidProbe P xs = true)
    (condDist : Fin P.q → Word P.M0 b.1 → ℝ) (hcond : ∀ r, IsProbDist (condDist r))
    (proj_w : Fin P.q → Word P.M0 b.1) (hproj_i : ∀ r, proj_w r i = xs r) :
    let p_i : Fin P.M0 → ℝ := fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condDist r x * (if x i = m then (1 : ℝ) else 0)
    (probeHeightQ T P xs : ℝ) - 2 * (P.B : ℝ) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condDist r x * (if x i ≠ proj_w r i then (1 : ℝ) else 0) ≤
    mainG T P p_i := by
  intro p_i
  have hp_i := qRole_pos_cond_marg_isProbDist P b hqR condDist hcond i
  let qIdx : ℕ := P.M0 * P.M0 + tupleToNat P.M0 P.q xs
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
  have hqIdx_lt : qIdx < P.M0 * P.M0 + P.M0 ^ P.q :=
    Nat.add_lt_add_left (tupleToNat_lt hM0_pos P.q xs) _
  have hle_sup : mainBayesLoss T P ⟨qIdx, hqIdx_lt⟩ p_i ≤ mainG T P p_i :=
    mainBayesLoss_le_mainG T P ⟨qIdx, hqIdx_lt⟩ p_i
  refine le_trans ?_ hle_sup
  unfold mainBayesLoss
  refine Finset.le_inf' _ _ (fun aMain _ => ?_)
  have hnat_eq : natToTuple hM0_pos P.q (qIdx - P.M0 * P.M0) = xs := by
    have hsub : qIdx - P.M0 * P.M0 = tupleToNat P.M0 P.q xs := by dsimp [qIdx]; omega
    rw [hsub]; ext r; exact digitAt_tupleToNat hM0_pos P.q xs r
  have hcost_pt : mainQuestionCostQ T P (xs aMain).1 qIdx aMain.1 =
      (P.q : ℚ) * probeHeightQ T P xs := by
    unfold mainQuestionCostQ
    have hnlt : ¬ qIdx < P.M0 * P.M0 := by dsimp [qIdx]; omega
    simp only [hnlt, ↓reduceIte, hnat_eq, hval, aMain.2, ↓reduceDIte]
  have hterm_ge : p_i (xs aMain) * (mainQuestionCostQ T P (xs aMain).1 qIdx aMain.1 : ℝ) ≤
      ∑ m : Fin P.M0, p_i m * (mainQuestionCostQ T P m.1 qIdx aMain.1 : ℝ) :=
    Finset.single_le_sum (fun m _ => mul_nonneg (hp_i.1 m) (Rat.cast_nonneg.mpr
      ((mainQuestionCostQ_bounds_and_zero T P hm hn hr m.1 qIdx).1 aMain).1))
      (Finset.mem_univ (xs aMain))
  have hp_ge : (1 / (P.q : ℝ)) * ∑ x : Word P.M0 b.1,
      condDist aMain x * (if x i = xs aMain then (1 : ℝ) else 0) ≤ p_i (xs aMain) := by
    dsimp [p_i]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun r : Fin P.q => ∑ x : Word P.M0 b.1,
        condDist r x * (if x i = xs aMain then (1 : ℝ) else 0))
      (fun r _ => Finset.sum_nonneg
        (fun x _ => mul_nonneg ((hcond r).1 x) (by split_ifs <;> norm_num)))
      (Finset.mem_univ aMain)) (by positivity)
  have hpr_pos : (0 : ℝ) < (probeHeightQ T P xs : ℝ) ∧
      (probeHeightQ T P xs : ℝ) < 2 * (P.B : ℝ) := by
    have h := probeHeightQ_bounds T P hm hn hr xs
    exact ⟨Rat.cast_pos.mpr h.1, by exact_mod_cast h.2⟩
  have hq_cancel : ((1 / (P.q : ℝ)) * ∑ x : Word P.M0 b.1,
      condDist aMain x * (if x i = xs aMain then (1 : ℝ) else 0)) *
      ((P.q : ℝ) * (probeHeightQ T P xs : ℝ)) =
      (probeHeightQ T P xs : ℝ) * ∑ x : Word P.M0 b.1,
        condDist aMain x * (if x i = xs aMain then (1 : ℝ) else 0) := by
    field [hqR.ne']
  have hsum_eq1 : (∑ x : Word P.M0 b.1, condDist aMain x *
      (if x i = xs aMain then (1 : ℝ) else 0)) =
      1 - ∑ x : Word P.M0 b.1, condDist aMain x * (if x i ≠ xs aMain then (1 : ℝ) else 0) := by
    have hpt : ∀ x : Word P.M0 b.1, condDist aMain x * (if x i = xs aMain then (1 : ℝ) else 0) =
        condDist aMain x - condDist aMain x * (if x i ≠ xs aMain then (1 : ℝ) else 0) :=
      fun x => by by_cases h : x i = xs aMain <;> simp [h]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib]
    refine congrArg (· - _) ?_
    exact (Finset.sum_congr (by congr 1) (fun _ _ => rfl)).trans (hcond aMain).2
  have herr_r_le : ∑ x : Word P.M0 b.1, condDist aMain x *
      (if x i ≠ proj_w aMain i then (1 : ℝ) else 0) ≤
      ∑ r : Fin P.q, ∑ x : Word P.M0 b.1, condDist r x *
        (if x i ≠ proj_w r i then (1 : ℝ) else 0) :=
    Finset.single_le_sum
      (f := fun r : Fin P.q => ∑ x : Word P.M0 b.1,
        condDist r x * (if x i ≠ proj_w r i then (1 : ℝ) else 0))
      (fun r _ => Finset.sum_nonneg (fun x _ => mul_nonneg
        ((hcond r).1 x) (by split_ifs <;> norm_num))) (Finset.mem_univ aMain)
  have hxs_a : xs aMain = proj_w aMain i := (hproj_i aMain).symm
  rw [hcost_pt] at hterm_ge; push_cast at hterm_ge
  have hmul_cost := mul_le_mul_of_nonneg_right hp_ge (mul_nonneg hqR.le hpr_pos.1.le)
  rw [hq_cancel, hsum_eq1] at hmul_cost
  have herrA_nn : 0 ≤ ∑ x : Word P.M0 b.1, condDist aMain x *
      (if x i ≠ proj_w aMain i then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg ((hcond aMain).1 x) (by split_ifs <;> norm_num))
  have hmul_err : (probeHeightQ T P xs : ℝ) *
      (∑ x : Word P.M0 b.1, condDist aMain x * (if x i ≠ proj_w aMain i then (1 : ℝ) else 0)) ≤
      2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condDist r x * (if x i ≠ proj_w r i then (1 : ℝ) else 0) :=
    mul_le_mul hpr_pos.2.le herr_r_le herrA_nn (by positivity)
  have hprod_sub : (probeHeightQ T P xs : ℝ) *
      (1 - ∑ x : Word P.M0 b.1, condDist aMain x *
        (if x i ≠ proj_w aMain i then (1 : ℝ) else 0)) =
      (probeHeightQ T P xs : ℝ) - (probeHeightQ T P xs : ℝ) *
        ∑ x : Word P.M0 b.1, condDist aMain x *
          (if x i ≠ proj_w aMain i then (1 : ℝ) else 0) := by ring
  rw [← hxs_a] at hmul_err hprod_sub
  linarith only [hterm_ge, hmul_cost, hmul_err, hprod_sub]

private lemma qRole_mask_pos_coord_eq (P : CompilerParams) (b : ℕ+)
    [Fintype (QRolePosChoice P)]
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin P.lSig, if S_mask R_tr i then
          gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ)))
    (ηDef : ProbeNoiseSpace P) (freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
    (posProb : QRolePermSpace P b → (Fin P.q → QRoleSeedRaw P b) → Fin b.1 →
      QRolePosChoice P → ℝ)
    (hpos_act : ∀ π fs i, (∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true) →
      ∀ η fr, posProb π fs i (η, fr) = probeNoiseProb P η * (if fr = freeDef then 1 else 0))
    (hpos_inact : ∀ π fs i, ¬ (∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true) →
      ∀ η fr, posProb π fs i (η, fr) = (if η = ηDef then 1 else 0) *
        ∏ r' : Fin P.q, fibPosMarg (fs r' (fun i' s => (π i' s) r')) i (fr r'))
    (π : QRolePermSpace P b) (fs : Fin P.q → QRoleSeedRaw P b) (r : Fin P.q)
    (f0 : QRoleSeedRaw P b) (y_id0 : Word P.M0 b.1) (i : Fin b.1)
    (hrf : (fun i' s => (π i' s) r) = (rawFiberEquiv P b.1 y_id0).1 ∧ fs r = f0) :
    (∑ pc : QRolePosChoice P,
      (if (if ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (π i s) r')
            (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
              (pFib (fs r' (fun i' s => (π i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P (fun s => (π i s) r) (pc.2 r).1 (pc.2 r).2) = y_id0 i
      then posProb π fs i pc else 0)) =
    fibPosMarg (f0 (rawFiberEquiv P b.1 y_id0).1) i
      (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1) := by
  classical
  let eRF := rawFiberEquiv P b.1
  let R_id0 := (eRF y_id0).1
  let R_id : Fin P.q → Fin b.1 → Fin 4 → Fin P.q := fun r' i' s => (π i' s) r'
  have hR_raw_eq : R_id r i = mainRaw P (y_id0 i).1 := by
    have h1 : R_id r = R_id0 := hrf.1
    have h2 : R_id0 i = mainRaw P (y_id0 i).1 := by
      have hy := (eRF.symm_apply_apply y_id0).symm
      have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
      rw [← hy] at h3; exact h3.symm
    rw [h1, h2]
  have hR_eq_f : fs r (R_id r) = f0 R_id0 := by dsimp [R_id]; rw [hrf.1, hrf.2]
  have hsum_pc : ∀ g : QRolePosChoice P → ℝ, (∑ pc : QRolePosChoice P, g pc) =
      ∑ η : ProbeNoiseSpace P, ∑ fr : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
        g (η, fr) := fun g => qRole_posChoice_sum_prod P g
  by_cases ha : ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true
  · have hm_i : S_mask (f0 R_id0) i = true := hR_eq_f ▸ ha r
    have hfib_eq_pos : fibPosMarg (f0 R_id0) i
        (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1) =
        (∏ ℓ : Fin P.lSig, gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask (f0 R_id0))
          (pFib (f0 R_id0)) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          (mainSig P (y_id0 i).1 ℓ)) * (1 / (P.T_tag : ℝ)) := by
      rw [hfibPos_eq]; dsimp only; simp only [hm_i, ↓reduceIte]
    rw [hfib_eq_pos, hsum_pc]
    have hpos_sum : (∑ η : ProbeNoiseSpace P, ∑ fr : Fin P.q → (Fin P.lSig →
        Fin P.q) × Fin P.T_tag,
        if probeNoiseTuple P (fun r' s => (π i s) r')
            (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
              (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r = y_id0 i
        then posProb π fs i (η, fr) else 0) =
        ∑ η : ProbeNoiseSpace P,
          if probeNoiseTuple P (fun r' s => (π i s) r')
              (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r = y_id0 i
          then probeNoiseProb P η else 0 := by
      refine Finset.sum_congr rfl (fun η _ => ?_)
      rw [Finset.sum_congr rfl (fun fr _ => by rw [hpos_act π fs i ha η fr])]
      split_ifs with hy
      · rw [← Finset.mul_sum, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, mul_one]
      · simp only [Finset.sum_const_zero]
    have hcond_strip : ∀ (η : ProbeNoiseSpace P)
        (fr : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag),
        (if (if ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true then
            probeNoiseTuple P (fun r' s => (π i s) r')
              (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r
          else mainIdxEncode P (R_id r i) (fr r).1 (fr r).2) = y_id0 i
          then posProb π fs i (η, fr) else 0) =
        (if probeNoiseTuple P (fun r' s => (π i s) r')
            (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
              (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r = y_id0 i
          then posProb π fs i (η, fr) else 0) := fun η fr => by
      by_cases h1 : ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true
      · rw [ite_true_eq _ _ h1]
      · exact absurd ha h1
    rw [Finset.sum_congr rfl (fun η _ => Finset.sum_congr rfl (fun fr _ => hcond_strip η fr))]
    rw [hpos_sum]
    have henc_iff : ∀ η : ProbeNoiseSpace P,
        (probeNoiseTuple P (fun r' s => (π i s) r')
          (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
            (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r = y_id0 i) ↔
        ((fun ℓ => applyDisjointErr (fun r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
          (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) (η.1 ℓ) r) =
          (fun ℓ => mainSig P (y_id0 i).1 ℓ) ∧ η.2 r = mainTag P (y_id0 i).1) := by
      intro η; constructor <;> intro h
      · dsimp [probeNoiseTuple] at h
        constructor
        · funext ℓ; have h1 := mainSig_mainIdxEncode P ((fun r' s => (π i s) r') r)
            (fun ℓ' => applyDisjointErr (fun r' => stepDetCenter P b.1
              (S_mask (fs r' (R_id r'))) (pFib (fs r' (R_id r')))
              (prodStepEquiv P b.1 (i, ℓ'.castSucc))) (η.1 ℓ') r) (η.2 r) ℓ
          rw [h] at h1; exact h1.symm
        · have h1 := mainTag_mainIdxEncode P ((fun r' s => (π i s) r') r)
            (fun ℓ' => applyDisjointErr (fun r' => stepDetCenter P b.1
              (S_mask (fs r' (R_id r'))) (pFib (fs r' (R_id r')))
              (prodStepEquiv P b.1 (i, ℓ'.castSucc))) (η.1 ℓ') r) (η.2 r)
          rw [h] at h1; exact h1.symm
      · dsimp [probeNoiseTuple]
        have hraw_r : (fun s => (π i s) r) = mainRaw P (y_id0 i).1 := hR_raw_eq
        rw [hraw_r, h.1, h.2, mainIdxEncode_eta]
    simp_rw [henc_iff]
    have hpn_m := (probeNoiseProb_props P (fun r' s => (π i s) r')
      (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
        (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))).2.2
      r (fun ℓ => mainSig P (y_id0 i).1 ℓ) (mainTag P (y_id0 i).1)
    rw [hpn_m, hR_eq_f]
  · rw [hsum_pc, Finset.sum_eq_single ηDef]
    · have hpos_val : ∀ fr : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
          (if (if ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true then
              probeNoiseTuple P (fun r' s => (π i s) r')
                (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                  (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) ηDef r
            else mainIdxEncode P (R_id r i) (fr r).1 (fr r).2) = y_id0 i
            then posProb π fs i (ηDef, fr) else 0) =
          if mainIdxEncode P (R_id r i) (fr r).1 (fr r).2 = y_id0 i
            then ∏ r' : Fin P.q, fibPosMarg (fs r' (R_id r')) i (fr r') else 0 := by
        intro fr; rw [hpos_inact π fs i ha ηDef fr]
        simp only [ha, ↓reduceIte, one_mul]; rfl
      rw [Finset.sum_congr rfl (fun fr _ => hpos_val fr)]
      have henc_iff : ∀ fr : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
          (mainIdxEncode P (R_id r i) (fr r).1 (fr r).2 = y_id0 i) ↔
          (fr r = (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1)) := by
        intro fr; constructor <;> intro h
        · refine Prod.ext (funext fun ℓ => ?_) ?_
          · have h1 := mainSig_mainIdxEncode P (R_id r i) (fr r).1 (fr r).2 ℓ
            rw [h] at h1; exact h1.symm
          · have h1 := mainTag_mainIdxEncode P (R_id r i) (fr r).1 (fr r).2
            rw [h] at h1; exact h1.symm
        · rw [hR_raw_eq, h]; exact mainIdxEncode_eta P (y_id0 i)
      simp_rw [henc_iff]
      rw [← hR_eq_f]
      exact prod_pi_eval_marginal (fun _ : Fin P.q => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
        (fun r' => fibPosMarg (fs r' (R_id r')) i)
        (fun r' => hfibPos_prob (fs r' (R_id r')) i) r
        (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1)
    · intro η _ hne; refine Finset.sum_eq_zero (fun fr _ => by
        rw [hpos_inact π fs i ha η fr]; simp only [hne, ↓reduceIte, zero_mul, ite_self])
    · intro hk; exact (hk (Finset.mem_univ _)).elim

private lemma qRole_mask_hmarg_all (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    [Fintype (QRolePermSpace P b)] [Fintype (QRoleSeedRaw P b)] [Fintype (QRolePosChoice P)]
    [DecidableEq (QRoleSeedRaw P b × Word P.M0 b.1)]
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (huRaw_eq : ∀ R, uRaw R = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_right : ∀ f y_id, margRight γ_1role (f, y_id) =
      uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
        pIdealFib (f (rawFiberEquiv P b.1 y_id).1) (rawFiberEquiv P b.1 y_id).2)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin P.lSig, if S_mask R_tr i then
          gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ)))
    (hpIdeal_pos_eq : ∀ (R_tr : Fin b.1 → Fin 4 → Fin P.q) (y_id : Word P.M0 b.1),
      pIdealFib R_tr (rawFiberEquiv P b.1 y_id).2 = ∏ i : Fin b.1,
        fibPosMarg R_tr i (fun ℓ => mainSig P (y_id i).1 ℓ, mainTag P (y_id i).1))
    (pPerm : QRolePermSpace P b → ℝ)
    (hpPerm_eq : ∀ π, pPerm π = 1 / ((Fintype.card (QRolePermSpace P b) : ℕ) : ℝ))
    (ηDef : ProbeNoiseSpace P) (freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
    (posProb : QRolePermSpace P b → (Fin P.q → QRoleSeedRaw P b) → Fin b.1 →
      QRolePosChoice P → ℝ)
    (hpos_act : ∀ π fs i, (∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true) →
      ∀ η fr, posProb π fs i (η, fr) = probeNoiseProb P η * (if fr = freeDef then 1 else 0))
    (hpos_inact : ∀ π fs i, ¬ (∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true) →
      ∀ η fr, posProb π fs i (η, fr) = (if η = ηDef then 1 else 0) *
        ∏ r' : Fin P.q, fibPosMarg (fs r' (fun i' s => (π i' s) r')) i (fr r'))
    (pAll : QRoleKappaAll P b → ℝ)
    (hpAll_eq : ∀ α, pAll α = pPerm α.1 * (∏ r : Fin P.q, pSeedRaw (α.2.1 r)) *
      ∏ i : Fin b.1, posProb α.1 α.2.1 i (α.2.2 i))
    (projAll : QRoleKappaAll P b → Fin P.q → (QRoleSeedRaw P b × Word P.M0 b.1))
    (hprojAll_eq : ∀ α r, projAll α r =
      (α.2.1 r, fun i =>
        if ∀ r', S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (α.1 i s) r')
            (fun ℓ r' => stepDetCenter P b.1
              (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) (α.2.2 i).1 r
        else mainIdxEncode P (fun s => (α.1 i s) r) ((α.2.2 i).2 r).1 ((α.2.2 i).2 r).2)) :
    ∀ (r : Fin P.q) (y : QRoleSeedRaw P b × Word P.M0 b.1),
      (∑ α : QRoleKappaAll P b, if projAll α r = y then pAll α else 0) =
      margRight γ_1role y := by
  intro r ⟨f0, y_id0⟩
  let eRF := rawFiberEquiv P b.1
  rw [hγ1_right f0 y_id0]
  let R_id0 := (eRF y_id0).1
  have hpi_sum_pv : ∀ π fs,
      (if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 then
        pPerm π * (∏ r', pSeedRaw (fs r')) *
          ∑ pv : Fin b.1 → QRolePosChoice P,
            (if (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then
              ∏ i : Fin b.1, posProb π fs i (pv i) else 0) else 0) =
      (if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 then
        pPerm π * (∏ r', pSeedRaw (fs r')) * pIdealFib (f0 R_id0) (eRF y_id0).2 else 0) := by
    intro π fs
    by_cases hrf : (fun i s => (π i s) r) = R_id0 ∧ fs r = f0
    · simp only [hrf]
      refine congrArg ((pPerm π * ∏ r', pSeedRaw (fs r')) * ·) ?_
      rw [hpIdeal_pos_eq (f0 R_id0) y_id0]
      let single_y : Fin b.1 → QRolePosChoice P → Fin P.M0 := fun i pc =>
        if ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (π i s) r')
            (fun ℓ r' => stepDetCenter P b.1
              (S_mask (fs r' (fun i' s => (π i' s) r')))
              (pFib (fs r' (fun i' s => (π i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P (fun s => (π i s) r) (pc.2 r).1 (pc.2 r).2
      have hsingle_eq : ∀ pv : Fin b.1 → QRolePosChoice P,
          (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = (fun i => single_y i (pv i)) := fun pv => by
        funext i; rw [hprojAll_eq]
      have hite_single : ∀ pv : Fin b.1 → QRolePosChoice P,
          (if (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then
            ∏ i : Fin b.1, posProb π fs i (pv i) else 0) =
          (if (fun i => single_y i (pv i)) = y_id0 then
            ∏ i : Fin b.1, posProb π fs i (pv i) else 0) := fun pv => by
        rw [hsingle_eq pv]
      rw [Finset.sum_congr rfl (fun pv _ => hite_single pv)]
      rw [qRole_pi_ite_eq_prod single_y (posProb π fs) y_id0]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      exact qRole_mask_pos_coord_eq P b pFib S_mask fibPosMarg hfibPos_prob hfibPos_eq ηDef
        freeDef posProb hpos_act hpos_inact π fs r f0 y_id0 i hrf
    · simp only [hrf, ↓reduceIte]
  have hsplit_all : (∑ α : QRoleKappaAll P b, if projAll α r = (f0, y_id0) then pAll α else 0) =
      (∑ π : QRolePermSpace P b, if (fun i s => (π i s) r) = R_id0 then pPerm π else 0) *
      (∑ fs : Fin P.q → QRoleSeedRaw P b, if fs r = f0 then ∏ r', pSeedRaw (fs r') else 0) *
      pIdealFib (f0 R_id0) (eRF y_id0).2 := by
    have hiff : ∀ (π : QRolePermSpace P b) (fs : Fin P.q → QRoleSeedRaw P b)
        (pv : Fin b.1 → QRolePosChoice P),
        (projAll ⟨π, fs, pv⟩ r = (f0, y_id0)) ↔
        ((fun i s => (π i s) r) = R_id0 ∧ fs r = f0 ∧
          (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0) := by
      intro π fs pv; constructor <;> intro h
      · have hf : fs r = f0 := by
          have h1 := congrArg Prod.fst h; rw [hprojAll_eq] at h1; exact h1
        have hy : (projAll ⟨π, fs, pv⟩ r).2 = y_id0 := congrArg Prod.snd h
        have hR : (fun i s => (π i s) r) = R_id0 := by
          ext i s
          have hyi : (projAll ⟨π, fs, pv⟩ r).2 i = y_id0 i := congrFun hy i
          have hm1 : mainRaw P ((projAll ⟨π, fs, pv⟩ r).2 i).1 s = (π i s) r := by
            rw [hprojAll_eq]; dsimp only; split_ifs
            · exact mainRaw_mainIdxEncode P _ _ _ s
            · exact mainRaw_mainIdxEncode P _ _ _ s
          have hm2 : mainRaw P (y_id0 i).1 s = R_id0 i s := by
            have hy0 := (eRF.symm_apply_apply y_id0).symm
            have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
            rw [← hy0] at h3; rw [h3]
          rw [← hm1, hyi, hm2]
        exact ⟨hR, hf, funext (fun i => congrFun hy i)⟩
      · refine Prod.ext ?_ h.2.2
        rw [hprojAll_eq]; exact h.2.1
    rw [show (∑ α : QRoleKappaAll P b, if projAll α r = (f0, y_id0) then pAll α else 0) =
        ∑ π : QRolePermSpace P b,
          ∑ fsp : (Fin P.q → QRoleSeedRaw P b) × (Fin b.1 → QRolePosChoice P),
            if projAll ⟨π, fsp⟩ r = (f0, y_id0) then pAll ⟨π, fsp⟩ else 0 from
        Fintype.sum_prod_type _]
    simp_rw [Fintype.sum_prod_type]
    have hite_rw : ∀ π fs pv,
        (if projAll ⟨π, fs, pv⟩ r = (f0, y_id0) then pAll ⟨π, fs, pv⟩ else 0) =
        if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 ∧
            (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then
          pAll ⟨π, fs, pv⟩ else 0 := fun π fs pv => by
      by_cases h : projAll ⟨π, fs, pv⟩ r = (f0, y_id0)
      · have h' := (hiff π fs pv).mp h
        have hL : (if projAll ⟨π, fs, pv⟩ r = (f0, y_id0) then pAll ⟨π, fs, pv⟩ else 0) =
            pAll ⟨π, fs, pv⟩ := by simp [h]
        have hR : (if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 ∧
            (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then pAll ⟨π, fs, pv⟩ else 0) =
            pAll ⟨π, fs, pv⟩ := by simp [h']
        rw [hL, hR]
      · have h' : ¬ ((fun i s => (π i s) r) = R_id0 ∧ fs r = f0 ∧
            (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0) := fun h2 => h ((hiff π fs pv).mpr h2)
        simp only [h, h', ↓reduceIte]
    have hrew1 : ∀ π fs, (∑ pv : Fin b.1 → QRolePosChoice P,
        if projAll ⟨π, fs, pv⟩ r = (f0, y_id0) then pAll ⟨π, fs, pv⟩ else 0) =
        if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 then
          pPerm π * (∏ r', pSeedRaw (fs r')) *
            ∑ pv : Fin b.1 → QRolePosChoice P,
              (if (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then
                ∏ i : Fin b.1, posProb π fs i (pv i) else 0) else 0 := by
      intro π fs
      rw [Finset.sum_congr rfl (fun pv _ => hite_rw π fs pv)]
      by_cases hrf : (fun i s => (π i s) r) = R_id0 ∧ fs r = f0
      · simp only [hrf, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun pv _ => ?_)
        rw [hpAll_eq]
        by_cases hpv : (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 <;> simp [hpv]
      · simp only [hrf, ↓reduceIte]
        exact Finset.sum_eq_zero (fun pv _ => by
          have hne : ¬ ((fun i s => (π i s) r) = R_id0 ∧ fs r = f0 ∧
              (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0) := fun h => hrf ⟨h.1, h.2.1⟩
          simp only [hne, ↓reduceIte])
    simp_rw [hrew1, hpi_sum_pv]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    by_cases hπ : (fun i s => (π i s) r) = R_id0
    · simp only [hπ, true_and, ↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun fs _ => ?_)
      split_ifs <;> ring
    · simp only [hπ, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hsplit_all]
  have hpi_perm : (∑ π : QRolePermSpace P b,
      if (fun i s => (π i s) r) = R_id0 then pPerm π else 0) = uRaw R_id0 := by
    rw [huRaw_eq R_id0]
    have hsum_eq : (∑ π : QRolePermSpace P b,
        if (fun i s => (π i s) r) = R_id0 then pPerm π else 0) =
        @Finset.sum (Fin b.1 → Fin 4 → Equiv.Perm (Fin P.q)) ℝ _
          (@Finset.univ _ Pi.instFintype)
          (fun π => if (fun i s => (π i s) r) = R_id0 then
            1 / ((@Fintype.card (Fin b.1 → Fin 4 → Equiv.Perm (Fin P.q))
              Pi.instFintype : ℕ) : ℝ) else 0) := by
      refine (fintype_sum_inst_congr (α := QRolePermSpace P b) inferInstance Pi.instFintype _).trans
        (Finset.sum_congr rfl (fun π _ => ?_))
      by_cases hπ : (fun i s => (π i s) r) = R_id0
      · simp only [hπ, ↓reduceIte, hpPerm_eq π]
        rw [@Fintype.card_congr _ _ inferInstance Pi.instFintype (Equiv.refl _)]
      · simp only [hπ, ↓reduceIte]
    exact hsum_eq.trans (qRole_pi_perm_marginal P.q hq b r R_id0)
  have hseed_m : (∑ fs : Fin P.q → QRoleSeedRaw P b,
      if fs r = f0 then ∏ r', pSeedRaw (fs r') else 0) = pSeedRaw f0 :=
    prod_pi_eval_marginal (fun _ => QRoleSeedRaw P b) (fun _ => pSeedRaw) (fun _ => hpSeedRaw) r f0
  rw [hpi_perm, hseed_m]

private lemma qRole_mask_hprobe_all_ge (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hqR : (0 : ℝ) < (P.q : ℝ))
    (b : ℕ+) (hRa_bnd : 0 ≤ permTestRa P ∧ permTestRa P ≤ (P.B : ℝ))
    [Fintype (QRoleSeedRaw P b)]
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_prob : IsProbDist γ_1role)
    (projAll : QRoleKappaAll P b → Fin P.q → (QRoleSeedRaw P b × Word P.M0 b.1))
    (hprojAll_eq : ∀ α r, projAll α r =
      (α.2.1 r, fun i =>
        if ∀ r', S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (α.1 i s) r')
            (fun ℓ r' => stepDetCenter P b.1
              (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) (α.2.2 i).1 r
        else mainIdxEncode P (fun s => (α.1 i s) r) ((α.2.2 i).2 r).1 ((α.2.2 i).2 r).2)) :
    ∀ α : QRoleKappaAll P b, ∀ i : Fin b.1,
      let Sbar_i := (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)
      (if 0 < Sbar_i ∧ Sbar_i < 1 then (1 : ℝ) else 0) +
        (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) ≤
      Sbar_i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
        permTestH0 P * min Sbar_i (1 - Sbar_i) := by
  classical
  intro α i Sbar_i
  have hcond_p := condRightDist_props hγ1_prob
  let p_α_i : Fin P.M0 → ℝ := fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
    ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
      (if x i = m then (1 : ℝ) else 0)
  have hp_α_i := qRole_pos_cond_marg_isProbDist P b hqR
    (fun r => condRightDist γ_1role (projAll α r)) (fun r => hcond_p.1 _) i
  have hg_bnd := mainG_bounds T P hm hn hr hp_α_i
  have hCm := permTestCmain_bounds P
  have hCm_sub_Ra : permTestCmain P - permTestRa P = (P.B : ℝ) + permTestDs P := by
    unfold permTestRa permTestCmain; ring
  have hg_sub_le : -(2 * (P.B : ℝ)) ≤ mainG T P p_α_i - permTestCmain P + permTestRa P := by
    linarith only [hg_bnd.1, hCm.2.1, hRa_bnd.1]
  have hH0_gt : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P / (P.q : ℝ) := permTestH0_div_q_lower P
  have herr_nn : 0 ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
      condRightDist γ_1role (projAll α r) x * (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun x _ =>
      mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num))))
  by_cases hall_act : ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true
  · have hS1 : Sbar_i = 1 := by
      dsimp [Sbar_i]; simp only [hall_act, ↓reduceIte, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hqR.ne'
    rw [hS1]
    simp only [lt_self_iff_false, and_false, ↓reduceIte, sub_self, one_mul, zero_add]
    rw [min_eq_right zero_le_one, mul_zero, add_zero]
    have h_ite : (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
        (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
        else 0) =
        (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P) := by
      simp only [eq_true hall_act, ↓reduceIte]
    rw [h_ite]
    let xs : Fin P.q → Fin P.M0 := fun r => (projAll α r).2 i
    have hxs_eq : xs = probeNoiseTuple P (fun r' s => (α.1 i s) r')
        (fun ℓ r' => stepDetCenter P b.1 (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
          (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
        (α.2.2 i).1 := by
      ext r; dsimp [xs]; rw [hprojAll_eq]; simp only [eq_true hall_act, ↓reduceIte]
    have hlat : ∀ s : Fin 4, isLatinTuple P.q (fun r => (α.1 i s) r) = true := fun s => by
      unfold isLatinTuple; rw [decide_eq_true_eq]
      intro x; exact ⟨(α.1 i s).symm x, (α.1 i s).apply_symm_apply x⟩
    have hpr := probeHeightQ_disjoint_err_lower T P hm hn hr (fun r' s => (α.1 i s) r')
      (fun ℓ r' => stepDetCenter P b.1 (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
        (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
      (fun s => Or.inr (hlat s))
    have hval := hpr.1 (α.2.2 i).1
    rw [← hxs_eq] at hval
    have hmain_ge := qRole_probe_main_ge T P hm hn hr hq hqR b i xs hval
      (fun r => condRightDist γ_1role (projAll α r)) (fun r => hcond_p.1 _)
      (fun r => (projAll α r).2) (fun _ => rfl)
    linarith only [hmain_ge, hCm_sub_Ra]
  · by_cases hnone : ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = false
    · have hS0 : Sbar_i = 0 := by
        dsimp [Sbar_i]
        have h0 : ∑ r : Fin P.q, (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true
            then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero (fun r _ => by simp [hnone r])
        rw [h0, mul_zero]
      rw [hS0, sub_zero, min_eq_left zero_le_one]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_mul, mul_zero, add_zero, hall_act]
      linarith only [herr_nn]
    · have hmix_1 : 1 / (P.q : ℝ) ≤ Sbar_i ∧ Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
        have hex_t : ∃ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true := by
          by_contra hall; apply hnone; intro r
          by_cases ht : S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true
          · exact (hall ⟨r, ht⟩).elim
          · exact Bool.eq_false_iff.mpr ht
        have hex_f : ∃ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = false := by
          by_contra hall; apply hall_act; intro r; by_contra hf
          exact hall ⟨r, Bool.eq_false_iff.mpr hf⟩
        obtain ⟨rt', hrt'⟩ := hex_t; obtain ⟨rf', hrf'⟩ := hex_f
        have hge1 : (1 : ℝ) ≤ ∑ r : Fin P.q,
            if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then (1 : ℝ) else 0 :=
          le_trans (by simp [hrt']) (Finset.single_le_sum
            (f := fun r : Fin P.q =>
              if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ rt'))
        have hle_qm1 : (∑ r : Fin P.q,
            if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then (1 : ℝ) else 0) ≤
            (P.q : ℝ) - 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rf')]
          have hf0 : (if S_mask (α.2.1 rf' (fun i' s => (α.1 i' s) rf')) i = true
              then (1 : ℝ) else 0) = 0 := by simp [hrf']
          have hrest : ∑ r ∈ Finset.univ.erase rf',
              (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then (1 : ℝ) else 0) ≤
              (P.q : ℝ) - 1 := by
            calc
              _ ≤ ∑ _r ∈ Finset.univ.erase rf', (1 : ℝ) :=
                Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
              _ = ((P.q - 1 : ℕ) : ℝ) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ rf')]
              _ = (P.q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
          linarith only [hf0, hrest]
        dsimp [Sbar_i]; constructor
        · exact le_trans (by rw [mul_one])
            (mul_le_mul_of_nonneg_left hge1 (div_nonneg zero_le_one hqR.le))
        · have hqinv : (1 / (P.q : ℝ)) * ((P.q : ℝ) - 1) = 1 - 1 / (P.q : ℝ) := by
            field [hqR.ne']
          linarith only [hqinv,
            mul_le_mul_of_nonneg_left hle_qm1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
      have hmin_ge : 1 / (P.q : ℝ) ≤ min Sbar_i (1 - Sbar_i) :=
        le_min hmix_1.1 (by linarith only [hmix_1.2])
      have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
      have hprod_ge : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) := by
        have h1 : permTestH0 P * (1 / (P.q : ℝ)) = permTestH0 P / (P.q : ℝ) := by ring
        rw [← h1] at hH0_gt
        exact le_trans hH0_gt (mul_le_mul_of_nonneg_left hmin_ge hH0_nn)
      have hS1 : Sbar_i ≤ 1 := by
        linarith only [hmix_1.2, show (0 : ℝ) < 1 / (P.q : ℝ) by positivity]
      have hS0 : 0 ≤ Sbar_i := by
        linarith only [hmix_1.1, show (0 : ℝ) < 1 / (P.q : ℝ) by positivity]
      have hterm1 : -(2 * (P.B : ℝ)) ≤ Sbar_i *
          (mainG T P p_α_i - permTestCmain P + permTestRa P) := by
        have h1 : Sbar_i * (-(2 * (P.B : ℝ))) ≤
            Sbar_i * (mainG T P p_α_i - permTestCmain P + permTestRa P) :=
          mul_le_mul_of_nonneg_left hg_sub_le hS0
        have h2 : -(2 * (P.B : ℝ)) ≤ Sbar_i * (-(2 * (P.B : ℝ))) := by
          have h3 : Sbar_i * (2 * (P.B : ℝ)) ≤ 1 * (2 * (P.B : ℝ)) :=
            mul_le_mul_of_nonneg_right hS1 (by positivity)
          linarith only [h3]
        linarith only [h1, h2]
      have hmix_ind : (if 0 < Sbar_i ∧ Sbar_i < 1 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have h_ite_eq : (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) = 0 := by simp [hall_act]
      rw [h_ite_eq]
      linarith only [hmix_ind, hprod_ge, hterm1, herr_nn]

private lemma qRole_mask_hprobe_exp_nn (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (b : ℕ+)
    [Fintype (QRolePermSpace P b)] [Fintype (QRoleSeedRaw P b)] [Fintype (QRolePosChoice P)]
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (pPerm : QRolePermSpace P b → ℝ) (hpPerm : IsProbDist pPerm)
    (freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
    (posProb : QRolePermSpace P b → (Fin P.q → QRoleSeedRaw P b) → Fin b.1 →
      QRolePosChoice P → ℝ)
    (hposProb : ∀ π fs i, IsProbDist (posProb π fs i))
    (hpos_act : ∀ π fs i, (∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true) →
      ∀ η fr, posProb π fs i (η, fr) = probeNoiseProb P η * (if fr = freeDef then 1 else 0))
    (pAll : QRoleKappaAll P b → ℝ)
    (hpAll_eq : ∀ α, pAll α = pPerm α.1 * (∏ r : Fin P.q, pSeedRaw (α.2.1 r)) *
      ∏ i : Fin b.1, posProb α.1 α.2.1 i (α.2.2 i))
    (projAll : QRoleKappaAll P b → Fin P.q → (QRoleSeedRaw P b × Word P.M0 b.1))
    (hprojAll_eq : ∀ α r, projAll α r =
      (α.2.1 r, fun i =>
        if ∀ r', S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (α.1 i s) r')
            (fun ℓ r' => stepDetCenter P b.1
              (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) (α.2.2 i).1 r
        else mainIdxEncode P (fun s => (α.1 i s) r) ((α.2.2 i).2 r).1 ((α.2.2 i).2 r).2)) :
    ∀ i : Fin b.1, 0 ≤ ∑ α : QRoleKappaAll P b, pAll α *
      (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
        (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
      else 0) := by
  classical
  intro i
  rw [show (∑ α : QRoleKappaAll P b, pAll α *
      (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
        (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
      else 0)) =
      ∑ π : QRolePermSpace P b, ∑ fsp : (Fin P.q → QRoleSeedRaw P b) × (Fin b.1 → QRolePosChoice P),
        pAll ⟨π, fsp⟩ * (if ∀ r, S_mask (fsp.1 r (fun i' s => (π i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll ⟨π, fsp⟩ r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
        else 0) from Fintype.sum_prod_type _]
  refine Finset.sum_nonneg (fun π _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonneg (fun fs _ => ?_)
  by_cases ha : ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true
  · simp only [eq_true ha, ↓reduceIte]
    have hlat : ∀ s : Fin 4, isLatinTuple P.q (fun r => (π i s) r) = true := fun s => by
      unfold isLatinTuple; rw [decide_eq_true_eq]
      intro x; exact ⟨(π i s).symm x, (π i s).apply_symm_apply x⟩
    let Ccol : Fin P.lSig → Fin P.q → Fin P.q := fun ℓ r' =>
      stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
        (pFib (fs r' (fun i' s => (π i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))
    let gVal : ProbeNoiseSpace P → ℝ := fun η =>
      (probeHeightQ T P (probeNoiseTuple P (fun r' s => (π i s) r') Ccol η) : ℝ) -
        ((P.B : ℝ) + permTestDs P)
    have hpr := (probeHeightQ_disjoint_err_lower T P hm hn hr (fun r' s => (π i s) r') Ccol
      (fun s => Or.inr (hlat s))).2.2 hlat
    have hpt_pv : ∀ pv : Fin b.1 → QRolePosChoice P, pAll ⟨π, fs, pv⟩ *
        ((probeHeightQ T P (fun r => (projAll ⟨π, fs, pv⟩ r).2 i) : ℝ) -
          ((P.B : ℝ) + permTestDs P)) =
        pPerm π * (∏ r, pSeedRaw (fs r)) *
          ((∏ j : Fin b.1, posProb π fs j (pv j)) * gVal (pv i).1) := fun pv => by
      have hxs : (fun r => (projAll ⟨π, fs, pv⟩ r).2 i) =
          probeNoiseTuple P (fun r' s => (π i s) r') Ccol (pv i).1 := by
        ext r; rw [hprojAll_eq]; simp only [eq_true ha, ↓reduceIte]; rfl
      rw [hxs, hpAll_eq]; dsimp only [gVal]; ring
    rw [Finset.sum_congr rfl (fun pv _ => hpt_pv pv), ← Finset.mul_sum]
    rw [qRole_pi_eval_expectation (posProb π fs) (hposProb π fs) i (fun pc => gVal pc.1)]
    have hact_eq : ∀ η, posProb π fs i (η, freeDef) = probeNoiseProb P η := fun η => by
      rw [hpos_act π fs i ha η freeDef]; simp only [↓reduceIte, mul_one]
    have hact_ne : ∀ η fr, fr ≠ freeDef → posProb π fs i (η, fr) = 0 := fun η fr hne => by
      rw [hpos_act π fs i ha η fr]; simp only [hne, ↓reduceIte, mul_zero]
    rw [qRole_posChoice_sum_freeDef P freeDef (posProb π fs i) hact_eq hact_ne gVal]
    exact mul_nonneg (mul_nonneg (hpPerm.1 π) (Finset.prod_nonneg (fun r _ => hpSeedRaw.1 _))) hpr
  · simp only [ha, ↓reduceIte, mul_zero, Finset.sum_const_zero, le_rfl]

private lemma mainRaw_ite_idx (P : CompilerParams) (c : Prop) [Decidable c]
    (x1 x2 : Fin P.M0) (r0 : Fin 4 → Fin P.q)
    (hx1 : ∀ s, mainRaw P x1.1 s = r0 s) (hx2 : ∀ s, mainRaw P x2.1 s = r0 s) (s : Fin 4) :
    mainRaw P (if c then x1 else x2).1 s = r0 s := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact hx1 s
  · simp only [hc, ↓reduceIte]; exact hx2 s

private lemma qRole_mask_eRF_projAll_fst (P : CompilerParams) (b : ℕ+)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (projAll : QRoleKappaAll P b → Fin P.q → (QRoleSeedRaw P b × Word P.M0 b.1))
    (hprojAll_eq : ∀ α r, projAll α r =
      (α.2.1 r, fun i =>
        if ∀ r', S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (α.1 i s) r')
            (fun ℓ r' => stepDetCenter P b.1
              (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) (α.2.2 i).1 r
        else mainIdxEncode P (fun s => (α.1 i s) r) ((α.2.2 i).2 r).1 ((α.2.2 i).2 r).2))
    (π : QRolePermSpace P b) (fs : Fin P.q → QRoleSeedRaw P b)
    (pv : Fin b.1 → QRolePosChoice P) (r : Fin P.q) :
    (rawFiberEquiv P b.1 (projAll ⟨π, fs, pv⟩ r).2).1 = fun i' s => (π i' s) r := by
  let eRF := rawFiberEquiv P b.1
  funext i' s
  have h3 := rawFiberEquiv_symm_mainRaw P b.1 (eRF (projAll ⟨π, fs, pv⟩ r).2).1
    (eRF (projAll ⟨π, fs, pv⟩ r).2).2 i'
  rw [Prod.mk.eta, eRF.symm_apply_apply] at h3
  have hp : mainRaw P ((projAll ⟨π, fs, pv⟩ r).2 i').1 s = (π i' s) r := by
    rw [hprojAll_eq]
    exact mainRaw_ite_idx P _ _ _ (fun s' => (π i' s') r)
      (fun s' => mainRaw_mainIdxEncode P _ _ _ s')
      (fun s' => mainRaw_mainIdxEncode P _ _ _ s') s
  exact (congrFun h3 s).symm.trans hp

private lemma qRole_mask_hSbar_sum_eq (P : CompilerParams) (b : ℕ+) (hqR : (0 : ℝ) < (P.q : ℝ))
    [Fintype (QRolePermSpace P b)] [Fintype (QRoleSeedRaw P b)] [Fintype (QRolePosChoice P)]
    [DecidableEq (QRoleSeedRaw P b × Word P.M0 b.1)]
    {u : ℝ} (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (hraw_cpl : IsProbDist γRaw ∧ margLeft γRaw = pRaw ∧
      (∀ R' : Fin b.1 → Fin 4 → Fin P.q,
        margRight γRaw R' = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)) ∧
      ∑ RR' : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q),
        γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) ≤
        Real.sqrt (2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)))
    (γFib : (Fin b.1 → Fin 4 → Fin P.q) →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ))
    (hfib_cpl : (∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R) ∧
      (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
          (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤ (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u ∧
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R)) ≤
        (b.1 : ℝ) * log2 (P.M0 : ℝ) -
          permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
              ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
          (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u)
    (pSeedRaw : QRoleSeedRaw P b → ℝ)
    (hseed_marg : ∀ R_id R_tr : Fin b.1 → Fin 4 → Fin P.q,
      (∑ f : QRoleSeedRaw P b, if f R_id = R_tr then pSeedRaw f else 0) =
        condRightDist γRaw R_id R_tr)
    (_hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Fin b.1 → Fin 4 → Fin P.q,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (huRaw_eq : ∀ R, uRaw R = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_eq : ∀ x_tr f y_id, γ_1role (x_tr, (f, y_id)) =
      if (rawFiberEquiv P b.1 x_tr).1 = f (rawFiberEquiv P b.1 y_id).1 then
        uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
          γFib (f (rawFiberEquiv P b.1 y_id).1)
            ((rawFiberEquiv P b.1 x_tr).2, (rawFiberEquiv P b.1 y_id).2)
      else 0)
    (pAll : QRoleKappaAll P b → ℝ)
    (projAll : QRoleKappaAll P b → Fin P.q → (QRoleSeedRaw P b × Word P.M0 b.1))
    (hprojAll_eq : ∀ α r, projAll α r =
      (α.2.1 r, fun i =>
        if ∀ r', S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (α.1 i s) r')
            (fun ℓ r' => stepDetCenter P b.1
              (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) (α.2.2 i).1 r
        else mainIdxEncode P (fun s => (α.1 i s) r) ((α.2.2 i).2 r).1 ((α.2.2 i).2 r).2))
    (hmarg_all : ∀ r y, (∑ α : QRoleKappaAll P b, if projAll α r = y then pAll α else 0) =
      margRight γ_1role y) :
    ∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) =
    ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
      (if S_mask R i then (1 : ℝ) else 0) := by
  let eRF := rawFiberEquiv P b.1
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  have hsplit : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0))) =
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : QRoleKappaAll P b, pAll α *
        ∑ i : Fin b.1, (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i
          then (1 : ℝ) else 0) := by
    have hα : ∀ α : QRoleKappaAll P b, (pAll α * ∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) =
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q, pAll α * ∑ i : Fin b.1,
          (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0) := by
      intro α; obtain ⟨π, fs, pv⟩ := α
      have hrew : ∀ r i, S_mask ((projAll ⟨π, fs, pv⟩ r).1 (eRF (projAll ⟨π, fs, pv⟩ r).2).1) i =
          S_mask (fs r (fun i' s => (π i' s) r)) i := fun r i => by
        rw [qRole_mask_eRF_projAll_fst P b pFib S_mask projAll hprojAll_eq π fs pv r,
          hprojAll_eq]
      have h1 : (∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) =
          (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ i : Fin b.1,
            (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hrew]; rw [h1, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl (fun α _ => hα α), ← Finset.mul_sum]
    congr 1; exact Finset.sum_comm
  have hrole : ∀ r : Fin P.q, (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)) =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        (if S_mask R i then (1 : ℝ) else 0) := by
    intro r
    have hmarg_m : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)) =
        ∑ y : Ω1, margRight γ_1role y * ∑ i : Fin b.1,
          (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := by
      have hpt : ∀ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
          (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0) =
          ∑ y : Ω1, (if projAll α r = y then pAll α else 0) * ∑ i : Fin b.1,
            (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := fun α => by
        rw [Finset.sum_eq_single (projAll α r)]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_all r y])
    rw [hmarg_m]
    have hswap : (∑ y : Ω1, margRight γ_1role y * ∑ i : Fin b.1,
        (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0)) =
        ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy * ∑ i : Fin b.1,
          (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0) := by
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp only [margRight]; rw [Finset.sum_mul]
    rw [hswap, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
    have hu_eq_mr : uRaw = margRight γRaw := by
      ext R_id; rw [huRaw_eq R_id]; exact (hraw_cpl.2.2.1 R_id).symm
    rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
    have hstep1 : ∀ R_id, (∑ y_fib_id, ∑ f : QRoleSeedRaw P b, ∑ R_tr, ∑ y_fib_tr,
        γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
          ∑ i : Fin b.1, (if S_mask (f (eRF (eRF.symm (R_id,
              y_fib_id))).1) i then (1 : ℝ) else 0)) =
        ∑ R_tr, γRaw (R_tr, R_id) * ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := by
      intro R_id
      have h1 : ∀ y_fib_id, (eRF (eRF.symm (R_id, y_fib_id))).1 = R_id := fun _ =>
        congrArg Prod.fst (eRF.apply_symm_apply _)
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hf_step : ∀ f : QRoleSeedRaw P b, (∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
            ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
          pSeedRaw f * uRaw R_id * ∑ i : Fin b.1,
              (if S_mask (f R_id) i then (1 : ℝ) else 0) := by
        intro f; rw [Finset.sum_comm]
        have hR_s : ∑ R_tr, ∑ y_fib_id, ∑ y_fib_tr,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
            uRaw R_id * pSeedRaw f := by
          rw [Finset.sum_eq_single (f R_id)]
          · have hpt : ∀ y_fib_id, ∑ y_fib_tr,
                γ_1role (eRF.symm (f R_id, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
                uRaw R_id * pSeedRaw f * pIdealFib (f R_id) y_fib_id := fun y_fib_id => by
              have h2 : ∀ y_fib_tr, γ_1role (eRF.symm (f R_id, y_fib_tr),
                  (f, eRF.symm (R_id, y_fib_id))) =
                  uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr,
                      y_fib_id) := fun y_fib_tr => by
                rw [hγ1_eq]
                have ha : rawFiberEquiv P b.1 (eRF.symm (f R_id, y_fib_tr)) = (f R_id, y_fib_tr) :=
                  eRF.apply_symm_apply _
                have hb : rawFiberEquiv P b.1 (eRF.symm (R_id, y_fib_id)) = (R_id, y_fib_id) :=
                  eRF.apply_symm_apply _
                rw [ha, hb]; simp only [↓reduceIte]
              simp_rw [h2, ← Finset.mul_sum]
              congr 1; exact congrFun (hfib_cpl.1 (f R_id)).2.2.2 y_fib_id
            rw [Finset.sum_congr rfl (fun y_fib_id _ => hpt y_fib_id), ← Finset.mul_sum,
              (hfib_cpl.1 (f R_id)).1.2, mul_one]
          · intro R_tr _ hne; refine Finset.sum_eq_zero (fun y_fib_id _ =>
              Finset.sum_eq_zero (fun y_fib_tr _ => by
                rw [hγ1_eq]
                have ha : rawFiberEquiv P b.1 (eRF.symm (R_tr, y_fib_tr)) = (R_tr, y_fib_tr) :=
                  eRF.apply_symm_apply _
                have hb : rawFiberEquiv P b.1 (eRF.symm (R_id, y_fib_id)) = (R_id, y_fib_id) :=
                  eRF.apply_symm_apply _
                rw [ha, hb]; simp only [hne, ↓reduceIte]))
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        simp_rw [← Finset.sum_mul]; rw [hR_s]; ring
      rw [Finset.sum_congr rfl (fun f _ => hf_step f)]
      have hgrp : (∑ f : QRoleSeedRaw P b, pSeedRaw f * uRaw R_id *
          ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
          ∑ R_tr : Fin b.1 → Fin 4 → Fin P.q,
            (∑ f : QRoleSeedRaw P b, if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
              ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := by
        have hpt : ∀ f : QRoleSeedRaw P b, pSeedRaw f * uRaw R_id *
            ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0) =
            ∑ R_tr, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
              ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := fun f => by
          rw [Finset.sum_eq_single (f R_id)]
          · simp
          · intro R_tr _ hne; simp [hne.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun R_tr _ => by simp_rw [← Finset.sum_mul])
      rw [hgrp]
      refine Finset.sum_congr rfl (fun R_tr _ => ?_)
      rw [hseed_marg R_id R_tr, mul_comm _ (uRaw _), hu_eq_mr]
      by_cases hu0 : margRight γRaw R_id = 0
      · have h0 : γRaw (R_tr, R_id) = 0 := by
          have hsum : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
          rw [hu0] at hsum
          exact le_antisymm (le_trans (Finset.single_le_sum (f := fun R' => γRaw (R', R_id))
            (fun R' _ => hraw_cpl.1.1 (R', R_id)) (Finset.mem_univ R_tr)) hsum.le)
            (hraw_cpl.1.1 _)
        rw [hu0, zero_mul, h0, zero_mul]
      · simp only [condRightDist, hu0, ↓reduceIte]; rw [mul_div_cancel₀ _ hu0]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun R_tr _ => by
      rw [← Finset.sum_mul]; congr 1; exact congrFun hraw_cpl.2.1 R_tr)
  rw [hsplit]
  simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hqR.ne', one_mul]

private lemma qRole_mask_herr_sum_all (P : CompilerParams) (b : ℕ+)
    [Fintype (QRolePermSpace P b)] [Fintype (QRoleSeedRaw P b)] [Fintype (QRolePosChoice P)]
    [DecidableEq (QRoleSeedRaw P b × Word P.M0 b.1)]
    {u : ℝ} (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_prob : IsProbDist γ_1role)
    (hγ1_edits : ∑ xy : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u)
    (pAll : QRoleKappaAll P b → ℝ)
    (projAll : QRoleKappaAll P b → Fin P.q → (QRoleSeedRaw P b × Word P.M0 b.1))
    (hmarg_all : ∀ r y, (∑ α : QRoleKappaAll P b, if projAll α r = y then pAll α else 0) =
      margRight γ_1role y) :
    (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
        (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) ≤
    2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u) := by
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  have heq : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
        (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
      2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) := by
    have hα : ∀ α : QRoleKappaAll P b, (pAll α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ r : Fin P.q, pAll α * ∑ i : Fin b.1, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) := by
      intro α
      have h1 : (∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
          2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ i : Fin b.1, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projAll α r) x *
              (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [h1, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl (fun α _ => hα α), ← Finset.mul_sum]
    congr 1; exact Finset.sum_comm
  have hrole : ∀ r : Fin P.q, (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
        (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
      ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) := by
    intro r
    have hsplit : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
        ∑ y : Ω1, margRight γ_1role y * ∑ x : Word P.M0 b.1,
          condRightDist γ_1role y x * ∑ i : Fin b.1, (if x i ≠ y.2 i then (1 : ℝ) else 0) := by
      have hpt : ∀ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1, ∑ x,
          condRightDist γ_1role (projAll α r) x *
              (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) =
          ∑ y : Ω1, (if projAll α r = y then pAll α else 0) * ∑ x,
            condRightDist γ_1role y x * ∑ i, (if x i ≠ y.2 i then (1 : ℝ) else 0) := fun α => by
        rw [Finset.sum_eq_single (projAll α r)]
        · simp only [↓reduceIte]; congr 1
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        · intro y _ hy; simp [hy.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_all r y])
    rw [hsplit]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hy : margRight γ_1role y = 0
    · have h0 : γ_1role (x, y) = 0 := by
        have hsum : ∑ x', γ_1role (x', y) = margRight γ_1role y := rfl
        rw [hy] at hsum
        exact le_antisymm (le_trans (Finset.single_le_sum (fun x' _ => hγ1_prob.1 (x', y))
          (Finset.mem_univ x)) hsum.le) (hγ1_prob.1 (x, y))
      rw [hy, zero_mul, h0, zero_mul]
    · simp only [condRightDist, hy, ↓reduceIte]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
  rw [heq]; simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hγ1_edits (by positivity)) (by ring)

private lemma qRole_mask_hmix_bound (T : PermTest) (P : CompilerParams) (b : ℕ+)
    (hb_pos : (0 : ℝ) < (b.1 : ℝ))
    [Fintype (QRolePermSpace P b)] [Fintype (QRoleSeedRaw P b)] [Fintype (QRolePosChoice P)]
    (s u : ℝ) (hu0 : 0 < u) (hsu1 : s ≤ u)
    (px : Word P.M0 b.1 → ℝ) (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)
    (hH_px : shannonEntropy px =
      shannonEntropy pRaw + ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R))
    (hfib_h : ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R)) ≤
      (b.1 : ℝ) * log2 (P.M0 : ℝ) -
        permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
            ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
        (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u)
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_mask : ∑ xy : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if S_mask (xy.2.1 (rawFiberEquiv P b.1 xy.2.2).1) i then (1 : ℝ) else 0)| ≤
      4 * ((b.1 : ℝ) * u))
    (pAll : QRoleKappaAll P b → ℝ) (hpAll : IsProbDist pAll)
    (projAll : QRoleKappaAll P b → Fin P.q → (QRoleSeedRaw P b × Word P.M0 b.1))
    (hprojAll_eq : ∀ α r, projAll α r =
      (α.2.1 r, fun i =>
        if ∀ r', S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')) i = true then
          probeNoiseTuple P (fun r' s => (α.1 i s) r')
            (fun ℓ r' => stepDetCenter P b.1
              (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r')))
              (prodStepEquiv P b.1 (i, ℓ.castSucc))) (α.2.2 i).1 r
        else mainIdxEncode P (fun s => (α.1 i s) r) ((α.2.2 i).2 r).1 ((α.2.2 i).2 r).2))
    (hq61_all : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((projAll α r).1 (rawFiberEquiv P b.1 (projAll α r).2).1) i
            then (1 : ℝ) else 0)) *
        (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
       permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((projAll α r).1 (rawFiberEquiv P b.1 (projAll α r).2).1) i
            then (1 : ℝ) else 0))
        (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((projAll α r).1 (rawFiberEquiv P b.1 (projAll α r).2).1) i
            then (1 : ℝ) else 0)))) ≤
      (shannonEntropy px - (b.1 : ℝ) * log2 (P.M0 : ℝ) + (b.1 : ℝ) * s) +
      (2 * (P.B : ℝ) + permTestH0 P) *
        ∑ xy : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1),
          γ_1role xy * ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
            (if S_mask (xy.2.1 (rawFiberEquiv P b.1 xy.2.2).1) i then (1 : ℝ) else 0)|)
    (hprobe_all_ge : ∀ α : QRoleKappaAll P b, ∀ i : Fin b.1,
      let Sbar_i := (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)
      (if 0 < Sbar_i ∧ Sbar_i < 1 then (1 : ℝ) else 0) +
        (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) ≤
      Sbar_i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
        permTestH0 P * min Sbar_i (1 - Sbar_i))
    (hprobe_exp_nn : ∀ i : Fin b.1, 0 ≤ ∑ α : QRoleKappaAll P b, pAll α *
      (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
        (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
      else 0))
    (hSbar_sum_eq : ∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        (if S_mask R i then (1 : ℝ) else 0))
    (herr_sum_all : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) ≤
      2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u)) :
    (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
      then (1 : ℝ) else 0) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u := by
  let eRF := rawFiberEquiv P b.1
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  have hsum_ge_raw : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      (((if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0) +
        (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0)) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0))) ≤ _ :=
    Finset.sum_le_sum (s := (Finset.univ : Finset (QRoleKappaAll P b))) (fun α _ =>
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.1))) (fun i _ => hprobe_all_ge α i))
        (hpAll.1 α))
  have hsplit_lhs : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      (((if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0) +
        (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0)) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0))) =
      ((∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
          then (1 : ℝ) else 0)) +
      (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0))) -
      (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_ge := hsplit_lhs ▸ hsum_ge_raw
  have hE0_le : 1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
      4 * (2 * (P.B : ℝ) + permTestH0 P) + 2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8) ≤
      (permTestE0 P : ℝ) := permTestE0_lower P
  have hSbar_rew : ∀ α : QRoleKappaAll P b, ∀ i : Fin b.1,
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0) =
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0) := by
    intro α i; obtain ⟨π, fs, pv⟩ := α; congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [qRole_mask_eRF_projAll_fst P b pFib S_mask projAll hprojAll_eq π fs pv r,
      hprojAll_eq]
  have hRHS_split : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) *
        (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
       permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0))
        (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)))) =
      (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)) *
          (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
              (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
         permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0))
          (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)))) +
      permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        (if S_mask R i then (1 : ℝ) else 0) := by
    rw [← hSbar_sum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [mul_left_comm (permTestRa P), ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hSbar_rew α i]; ring
  have hprobe_tot_nn : 0 ≤ ∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
        (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
      else 0 := by
    have hswap : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
        else 0) =
        ∑ i : Fin b.1, ∑ α : QRoleKappaAll P b, pAll α *
          (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
            (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]; exact Finset.sum_nonneg (fun i _ => hprobe_exp_nn i)
  have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
  have h2BH0 : (2 * (P.B : ℝ) + permTestH0 P) *
      (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy * ∑ i : Fin b.1,
        |permTestTheta P (pbuf xy.1 i) - (if S_mask (xy.2.1 (eRF xy.2.2).1) i then 1 else 0)|) ≤
      (2 * (P.B : ℝ) + permTestH0 P) * (4 * ((b.1 : ℝ) * u)) :=
    mul_le_mul_of_nonneg_left hγ1_mask (by positivity)
  have hE0_mul : (b.1 : ℝ) * (1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
      4 * (2 * (P.B : ℝ) + permTestH0 P) +
      2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8)) * u ≤
      (b.1 : ℝ) * (permTestE0 P : ℝ) * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0_le hb_pos.le) hu0.le
  have hsu_mul : (b.1 : ℝ) * s ≤ (b.1 : ℝ) * u := mul_le_mul_of_nonneg_left hsu1 hb_pos.le
  have hcomb : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
      then (1 : ℝ) else 0) ≤
      (b.1 : ℝ) * (1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
        4 * (2 * (P.B : ℝ) + permTestH0 P) +
        2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8)) * u := by
    have hrew : (b.1 : ℝ) * (1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
        4 * (2 * (P.B : ℝ) + permTestH0 P) +
        2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8)) * u =
        (b.1 : ℝ) * u + (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u +
        (2 * (P.B : ℝ) + permTestH0 P) * (4 * ((b.1 : ℝ) * u)) +
        2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u) := by ring
    linarith only [hsum_ge, hRHS_split, hq61_all, hH_px, hraw_nn, hfib_h, h2BH0, herr_sum_all,
      hprobe_tot_nn, hsu_mul, hrew]
  exact le_trans hcomb hE0_mul

private lemma qRole_mask_posProb_isProbDist (P : CompilerParams) (b : ℕ+)
    (hq : 0 < P.q) [Fintype (QRolePosChoice P)]
    (_pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (ηDef : ProbeNoiseSpace P) (freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
    (posProb : QRolePermSpace P b → (Fin P.q → QRoleSeedRaw P b) → Fin b.1 →
      QRolePosChoice P → ℝ)
    (hpos_eq : ∀ π fs i pc, posProb π fs i pc =
      if ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true then
        probeNoiseProb P pc.1 * (if pc.2 = freeDef then 1 else 0)
      else (if pc.1 = ηDef then 1 else 0) *
        ∏ r : Fin P.q, fibPosMarg (fs r (fun i' s => (π i' s) r)) i (pc.2 r)) :
    ∀ π fs i, IsProbDist (posProb π fs i) := fun π fs i => by
  classical
  let R_id : Fin P.q → Fin b.1 → Fin 4 → Fin P.q := fun r i' s => (π i' s) r
  have hpn := (probeNoiseProb_props P (fun r => R_id r i) (fun _ _ => ⟨0, hq⟩)).1
  have hfp := prod_pi_isProbDist (fun _ : Fin P.q => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
    (fun r => fibPosMarg (fs r (R_id r)) i) (fun r => hfibPos_prob (fs r (R_id r)) i)
  by_cases ha : ∀ r, S_mask (fs r (R_id r)) i = true
  · have hval : ∀ pc, posProb π fs i pc =
        probeNoiseProb P pc.1 * (if pc.2 = freeDef then 1 else 0) := fun pc => by
      rw [hpos_eq]
      by_cases h1 : ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true
      · exact ite_true_eq _ _ h1
      · exact absurd (show ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true from ha) h1
    refine ⟨fun pc => ?_, ?_⟩
    · rw [hval pc]; split_ifs
      · exact mul_nonneg (hpn.1 _) zero_le_one
      · exact le_of_eq (mul_zero _).symm
    · simp_rw [hval]
      rw [qRole_posChoice_sum_prod P (fun pc => probeNoiseProb P pc.1 *
        (if pc.2 = freeDef then 1 else 0))]
      simp_rw [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte, mul_one]; exact hpn.2
  · have hval : ∀ pc, posProb π fs i pc =
        (if pc.1 = ηDef then 1 else 0) * ∏ r : Fin P.q,
          fibPosMarg (fs r (R_id r)) i (pc.2 r) := fun pc => by
      rw [hpos_eq]
      by_cases h1 : ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true
      · exact absurd (show ∀ r, S_mask (fs r (R_id r)) i = true from h1) ha
      · exact (ite_false_eq _ _ h1).trans rfl
    refine ⟨fun pc => ?_, ?_⟩
    · rw [hval pc]; split_ifs
      · exact mul_nonneg zero_le_one (hfp.1 _)
      · exact le_of_eq (zero_mul _).symm
    · simp_rw [hval]
      rw [qRole_posChoice_sum_prod P (fun pc => (if pc.1 = ηDef then 1 else 0) *
        ∏ r : Fin P.q, fibPosMarg (fs r (R_id r)) i (pc.2 r))]
      rw [Finset.sum_eq_single ηDef]
      · simp only [↓reduceIte, one_mul]; exact hfp.2
      · intro η _ hne; simp [hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim

private lemma qRole_mask_hp_mask_var (P : CompilerParams) (hq32 : 32 ≤ P.q) (b : ℕ+)
    [Fintype (QRolePermSpace P b)] [Fintype (QRoleSeedRaw P b)] [Fintype (QRolePosChoice P)]
    {u : ℝ} (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pRaw uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (hraw_left : margLeft γRaw = pRaw)
    (hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Fin b.1 → Fin 4 → Fin P.q,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (huRaw_eq : ∀ R, uRaw R = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
    (hu_mr : uRaw = margRight γRaw)
    (hseed_marg : ∀ R_id R_tr : Fin b.1 → Fin 4 → Fin P.q,
      (∑ f : QRoleSeedRaw P b, if f R_id = R_tr then pSeedRaw f else 0) =
        condRightDist γRaw R_id R_tr)
    (pPerm : QRolePermSpace P b → ℝ) (hpPerm : IsProbDist pPerm)
    (hpPerm_eq : ∀ π, pPerm π = 1 / ((Fintype.card (QRolePermSpace P b) : ℕ) : ℝ))
    (posProb : QRolePermSpace P b → (Fin P.q → QRoleSeedRaw P b) → Fin b.1 →
      QRolePosChoice P → ℝ)
    (hposProb : ∀ π fs i, IsProbDist (posProb π fs i))
    (pAll : QRoleKappaAll P b → ℝ)
    (hpAll_eq : ∀ α, pAll α = pPerm α.1 * (∏ r : Fin P.q, pSeedRaw (α.2.1 r)) *
      ∏ i : Fin b.1, posProb α.1 α.2.1 i (α.2.2 i))
    (p_mask : Fin b.1 → ℝ)
    (hp_mask_eq : ∀ i, p_mask i =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * (if S_mask R i then (1 : ℝ) else 0))
    (hmix_bound : (∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
      if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
      then (1 : ℝ) else 0) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u) :
    ∑ i : Fin b.1, p_mask i * (1 - p_mask i) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u := by
  classical
  have hi_le : ∀ i : Fin b.1, p_mask i * (1 - p_mask i) ≤ ∑ α : QRoleKappaAll P b, pAll α *
      (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
      then (1 : ℝ) else 0) := by
    intro i
    have hbd := qRole_anova_coord_bound P.q hq32 b S_mask pRaw uRaw pSeedRaw γRaw pPerm
      (fun π => hpPerm.1 π)
      (fun π => by
        rw [hpPerm_eq π, @Fintype.card_congr _ _ inferInstance Pi.instFintype (Equiv.refl _)])
      hraw_left hcondRaw (isProbDist_fintype_congr (α := QRoleSeedRaw P b) inferInstance
        Pi.instFintype hpSeedRaw)
      huRaw_eq hu_mr
      (fun R_id R_tr => (fintype_sum_inst_congr (α := QRoleSeedRaw P b) Pi.instFintype
        inferInstance _).trans (hseed_marg R_id R_tr))
      i (p_mask i) (hp_mask_eq i)
    have hsum_pv : (∑ α : QRoleKappaAll P b, pAll α *
        (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0)) =
        ∑ π : QRolePermSpace P b, pPerm π * ∑ fs : Fin P.q → QRoleSeedRaw P b,
          (∏ r, pSeedRaw (fs r)) *
          (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) ∧
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) < 1
          then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun π _ => ?_)
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun fs _ => ?_)
      have hpi_sum : ∑ pv : Fin b.1 → QRolePosChoice P, pAll ⟨π, fs, pv⟩ =
          pPerm π * ∏ r, pSeedRaw (fs r) := by
        simp_rw [hpAll_eq, ← Finset.mul_sum]
        rw [(prod_pi_isProbDist _ (posProb π fs) (hposProb π fs)).2, mul_one]
      dsimp only
      have hfactor : (∑ pv : Fin b.1 → QRolePosChoice P, pAll ⟨π, fs, pv⟩ *
          (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) ∧
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) < 1
          then (1 : ℝ) else 0)) =
          (∑ pv : Fin b.1 → QRolePosChoice P, pAll ⟨π, fs, pv⟩) *
          (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) ∧
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) < 1
          then (1 : ℝ) else 0) := (Finset.sum_mul _ _ _).symm
      refine hfactor.trans ?_
      rw [hpi_sum, mul_assoc]
    refine le_trans hbd (le_of_eq (Eq.trans ?_ hsum_pv.symm))
    refine (fintype_sum_inst_congr (α := QRolePermSpace P b) _ inferInstance _).trans ?_
    exact Finset.sum_congr rfl (fun π _ => congrArg (pPerm π * ·)
      (fintype_sum_inst_congr (α := Fin P.q → QRoleSeedRaw P b) _ inferInstance _))
  have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.1))) (fun i _ => hi_le i)
  have hswap : (∑ i : Fin b.1, ∑ α : QRoleKappaAll P b, pAll α *
      (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
      then (1 : ℝ) else 0)) =
      ∑ α : QRoleKappaAll P b, pAll α * ∑ i : Fin b.1,
        (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun α _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap] at hsum_i
  exact le_trans hsum_i hmix_bound

private lemma qRole_mask_pAll_isProbDist (P : CompilerParams) (b : ℕ+)
    [Fintype (QRolePermSpace P b)] [Fintype (QRoleSeedRaw P b)] [Fintype (QRolePosChoice P)]
    (pPerm : QRolePermSpace P b → ℝ) (hpPerm : IsProbDist pPerm)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (posProb : QRolePermSpace P b → (Fin P.q → QRoleSeedRaw P b) → Fin b.1 →
      QRolePosChoice P → ℝ)
    (hposProb : ∀ π fs i, IsProbDist (posProb π fs i))
    (pAll : QRoleKappaAll P b → ℝ)
    (hpAll_eq : ∀ α, pAll α = pPerm α.1 * (∏ r : Fin P.q, pSeedRaw (α.2.1 r)) *
      ∏ i : Fin b.1, posProb α.1 α.2.1 i (α.2.2 i)) :
    IsProbDist pAll := by
  classical
  refine ⟨fun α => ?_, ?_⟩
  · rw [hpAll_eq]
    exact mul_nonneg (mul_nonneg (hpPerm.1 α.1)
      (Finset.prod_nonneg (fun r _ => hpSeedRaw.1 (α.2.1 r))))
      (Finset.prod_nonneg (fun i _ => (hposProb α.1 α.2.1 i).1 (α.2.2 i)))
  · simp_rw [hpAll_eq]; rw [Fintype.sum_prod_type]
    have h1 : ∀ π : QRolePermSpace P b,
        (∑ fsp : (Fin P.q → QRoleSeedRaw P b) × (Fin b.1 → QRolePosChoice P),
          pPerm π * (∏ r : Fin P.q, pSeedRaw (fsp.1 r)) *
            ∏ i : Fin b.1, posProb π fsp.1 i (fsp.2 i)) = pPerm π := fun π => by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ fs : Fin P.q → QRoleSeedRaw P b, (∑ pv : Fin b.1 → QRolePosChoice P,
          pPerm π * (∏ r : Fin P.q, pSeedRaw (fs r)) *
            ∏ i : Fin b.1, posProb π fs i (pv i)) =
          pPerm π * (∏ r : Fin P.q, pSeedRaw (fs r)) := fun fs => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [(prod_pi_isProbDist (fun _ => QRolePosChoice P) (posProb π fs)
          (hposProb π fs)).2, mul_one]
      rw [Finset.sum_congr rfl (fun fs _ => h2 fs), ← Finset.mul_sum,
        (prod_pi_isProbDist (fun _ => QRoleSeedRaw P b) (fun _ => pSeedRaw)
          (fun _ => hpSeedRaw)).2, mul_one]
    rw [Finset.sum_congr rfl (fun π _ => h1 π), hpPerm.2]

lemma permTest_extract_mask_var (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    (s u : ℝ) (hu0 : 0 < u) (hsu1 : s ≤ u)
    (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    (pRaw : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) → ℝ)
    (_hpRaw_prob : IsProbDist pRaw)
    (pFib : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) →
      (∀ k : Fin (b.1 * ((compilerParamsOf T D r0 rt).lSig + 1)),
        stepAlpha (compilerParamsOf T D r0 rt) b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) → Fin b.1 → Bool)
    (hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * ((compilerParamsOf T D r0 rt).kPow : ℝ) - shannonEntropy pRaw)
    (hH_px : shannonEntropy (margLeft (fun xy =>
        μ ((permTestMainEquivBuf (compilerParamsOf T D r0 rt) b.1).symm xy))) =
      shannonEntropy pRaw +
        ∑ R : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q,
          pRaw R * shannonEntropy (pFib R))
    (γRaw : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) ×
      (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) → ℝ)
    (hraw_cpl : IsProbDist γRaw ∧ margLeft γRaw = pRaw ∧
      (∀ R' : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q,
        margRight γRaw R' = 1 / (((compilerParamsOf T D r0 rt).q ^ (b.1 * 4) : ℕ) : ℝ)) ∧
      ∑ RR' : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) ×
          (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q),
        γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) ≤
        Real.sqrt (2 * (b.1 : ℝ) *
          ((b.1 : ℝ) * 4 * ((compilerParamsOf T D r0 rt).kPow : ℝ) - shannonEntropy pRaw)))
    (pIdealFib : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) →
      (∀ k : Fin (b.1 * ((compilerParamsOf T D r0 rt).lSig + 1)),
        stepAlpha (compilerParamsOf T D r0 rt) b.1 k) → ℝ)
    (γFib : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) →
      ((∀ k : Fin (b.1 * ((compilerParamsOf T D r0 rt).lSig + 1)),
          stepAlpha (compilerParamsOf T D r0 rt) b.1 k) ×
       (∀ k : Fin (b.1 * ((compilerParamsOf T D r0 rt).lSig + 1)),
          stepAlpha (compilerParamsOf T D r0 rt) b.1 k) → ℝ))
    (hfib_cpl : (∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R) ∧
      (∑ R : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q, pRaw R *
        ∑ yy' : (∀ k : Fin (b.1 * ((compilerParamsOf T D r0 rt).lSig + 1)),
            stepAlpha (compilerParamsOf T D r0 rt) b.1 k) ×
          (∀ k : Fin (b.1 * ((compilerParamsOf T D r0 rt).lSig + 1)),
            stepAlpha (compilerParamsOf T D r0 rt) b.1 k),
          γFib R yy' * ∑ k : Fin (b.1 * ((compilerParamsOf T D r0 rt).lSig + 1)),
            (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤
        (b.1 : ℝ) * (((compilerParamsOf T D r0 rt).lSig : ℝ) + 6) * u ∧
      ((b.1 : ℝ) * 4 * ((compilerParamsOf T D r0 rt).kPow : ℝ) +
        ∑ R : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q,
          pRaw R * shannonEntropy (pFib R)) ≤
        (b.1 : ℝ) * log2 ((compilerParamsOf T D r0 rt).M0 : ℝ) -
          permTestRa (compilerParamsOf T D r0 rt) *
            ∑ R : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q, pRaw R *
              ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
          (b.1 : ℝ) * ((compilerParamsOf T D r0 rt).Sa : ℝ) *
            (((compilerParamsOf T D r0 rt).lSig : ℝ) + 5) * u)
    (pSeedRaw : ((Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) →
      Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) → ℝ)
    (hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) → ℝ)
    (huRaw_eq : ∀ R, uRaw R = 1 / (((compilerParamsOf T D r0 rt).q ^ (b.1 * 4) : ℕ) : ℝ))
    (γ_1role : Word (compilerParamsOf T D r0 rt).M0 b.1 ×
      (((Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) →
        Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) ×
        Word (compilerParamsOf T D r0 rt).M0 b.1) → ℝ)
    (hγ1_prob : IsProbDist γ_1role)
    (hγ1_left : margLeft γ_1role = margLeft (fun xy =>
      μ ((permTestMainEquivBuf (compilerParamsOf T D r0 rt) b.1).symm xy)))
    (hγ1_right : ∀ f y_id, margRight γ_1role (f, y_id) =
      uRaw (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).1 * pSeedRaw f *
        pIdealFib (f (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).1)
          (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).2)
    (hγ1_edits : ∑ xy : Word (compilerParamsOf T D r0 rt).M0 b.1 ×
      (((Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) →
        Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) ×
        Word (compilerParamsOf T D r0 rt).M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) ≤
      (b.1 : ℝ) * (((compilerParamsOf T D r0 rt).lSig : ℝ) + 8) * u)
    (hγ1_eq : ∀ x_tr f y_id, γ_1role (x_tr, (f, y_id)) =
      if (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 x_tr).1 =
          f (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).1 then
        uRaw (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).1 * pSeedRaw f *
          γFib (f (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).1)
            ((rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 x_tr).2,
             (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).2)
      else 0)
    (hγ1_mask : ∑ xy : Word (compilerParamsOf T D r0 rt).M0 b.1 ×
      (((Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) →
        Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) ×
        Word (compilerParamsOf T D r0 rt).M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, |permTestTheta (compilerParamsOf T D r0 rt)
        (fun y => ∑ v : Word (compilerParamsOf T D r0 rt).N_buf b.1,
          if v i = y then condProb (fun xy' =>
            μ ((permTestMainEquivBuf (compilerParamsOf T D r0 rt) b.1).symm xy')) xy.1 v else 0) -
        (if S_mask (xy.2.1 (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 xy.2.2).1) i
          then (1 : ℝ) else 0)| ≤
      4 * ((b.1 : ℝ) * u))
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q) → Fin b.1 →
      ((Fin (compilerParamsOf T D r0 rt).lSig → Fin (compilerParamsOf T D r0 rt).q) ×
        Fin (compilerParamsOf T D r0 rt).T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin (compilerParamsOf T D r0 rt).lSig,
        if S_mask R_tr i then
          gibbsSigCenterProb (compilerParamsOf T D r0 rt) ℓ
            (stepDetCenter (compilerParamsOf T D r0 rt) b.1 (S_mask R_tr) (pFib R_tr)
              (prodStepEquiv (compilerParamsOf T D r0 rt) b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / ((compilerParamsOf T D r0 rt).q : ℝ)) *
        (1 / ((compilerParamsOf T D r0 rt).T_tag : ℝ)))
    (hpIdeal_pos_eq : ∀ (R_tr : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q)
      (y_id : Word (compilerParamsOf T D r0 rt).M0 b.1),
      pIdealFib R_tr (rawFiberEquiv (compilerParamsOf T D r0 rt) b.1 y_id).2 = ∏ i : Fin b.1,
        fibPosMarg R_tr i
          (fun ℓ => mainSig (compilerParamsOf T D r0 rt) (y_id i).1 ℓ,
           mainTag (compilerParamsOf T D r0 rt) (y_id i).1))
    (p_mask : Fin b.1 → ℝ)
    (hp_mask_eq : ∀ i, p_mask i =
      ∑ R : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q, pRaw R *
        (if S_mask R i then (1 : ℝ) else 0))
    (hpSeed_eq : ∀ f, pSeedRaw f =
      ∏ R' : Fin b.1 → Fin 4 → Fin (compilerParamsOf T D r0 rt).q,
        condRightDist γRaw R' (f R')) :
    ∑ i : Fin b.1, p_mask i * (1 - p_mask i) ≤
      (b.1 : ℝ) * (permTestE0 (compilerParamsOf T D r0 rt) : ℝ) * u := by
  classical
  let P := compilerParamsOf T D r0 rt
  let eMB := permTestMainEquivBuf P b.1
  let px : Word P.M0 b.1 → ℝ := margLeft (fun xy => μ (eMB.symm xy))
  let pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun x i y =>
    ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ (eMB.symm xy)) x v else 0
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hD1_bnd := compilerParams_D1_bounds P
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  let eRF := rawFiberEquiv P b.1
  let SeedRaw := (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q
  let Ω1 := SeedRaw × Word P.M0 b.1
  let PermSpace := Fin b.1 → Fin 4 → Equiv.Perm (Fin P.q)
  let pPerm : PermSpace → ℝ := fun _ => 1 / ((Fintype.card PermSpace : ℕ) : ℝ)
  have hPerm_card_pos : 0 < Fintype.card PermSpace :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => Equiv.refl _⟩
  have hpPerm : IsProbDist pPerm := ⟨fun _ => by positivity, by
    simp [pPerm, (Nat.cast_pos.mpr hPerm_card_pos).ne']⟩
  let PosChoice := ProbeNoiseSpace P × (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
  let ηDef : ProbeNoiseSpace P := ⟨fun _ => none,
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 (compilerParams_q_le_T_tag P)⟩,
     fun _ _ h => Fin.ext (Fin.mk.inj h)⟩⟩
  let freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag :=
    fun _ => (fun _ => ⟨0, hq⟩, ⟨0, P.T_tag_pos⟩)
  let κ_all := PermSpace × (Fin P.q → SeedRaw) × (Fin b.1 → PosChoice)
  let : Fintype PermSpace := fintypeQRolePermSpace P b
  let : Fintype SeedRaw := fintypeQRoleSeedRaw P b
  let : Fintype PosChoice := fintypeQRolePosChoice P
  let : Fintype κ_all :=
    instFintypeProd PermSpace ((Fin P.q → SeedRaw) × (Fin b.1 → PosChoice))
  let : Nonempty κ_all :=
    ⟨⟨fun _ _ => Equiv.refl _, fun _ => id, fun _ => (ηDef, freeDef)⟩⟩
  let posProb : PermSpace → (Fin P.q → SeedRaw) → Fin b.1 → PosChoice → ℝ :=
    fun π fs i pc =>
      let R_id : Fin P.q → Fin b.1 → Fin 4 → Fin P.q := fun r i' s => (π i' s) r
      if ∀ r, S_mask (fs r (R_id r)) i = true then
        probeNoiseProb P pc.1 * (if pc.2 = freeDef then 1 else 0)
      else
        (if pc.1 = ηDef then 1 else 0) * ∏ r : Fin P.q, fibPosMarg (fs r (R_id r)) i (pc.2 r)
  have hposProb : ∀ π fs i, IsProbDist (posProb π fs i) :=
    qRole_mask_posProb_isProbDist P b hq pFib S_mask fibPosMarg hfibPos_prob ηDef freeDef posProb
      (fun _ _ _ _ => rfl)
  let pAll : κ_all → ℝ := fun α =>
    pPerm α.1 * (∏ r : Fin P.q, pSeedRaw (α.2.1 r)) *
      ∏ i : Fin b.1, posProb α.1 α.2.1 i (α.2.2 i)
  have hpAll : IsProbDist pAll :=
    qRole_mask_pAll_isProbDist P b pPerm hpPerm pSeedRaw hpSeedRaw posProb hposProb pAll
      (fun _ => rfl)
  let projAll : κ_all → Fin P.q → Ω1 := fun ⟨π, fs, pv⟩ r =>
    let R_id : Fin b.1 → Fin 4 → Fin P.q := fun i s => (π i s) r
    let y_id : Word P.M0 b.1 := fun i =>
      if ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true then
        probeNoiseTuple P (fun r' s => (π i s) r')
          (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
            (pFib (fs r' (fun i' s => (π i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          (pv i).1 r
      else
        mainIdxEncode P (R_id i) ((pv i).2 r).1 ((pv i).2 r).2
    (fs r, y_id)
  have hmarg_all : ∀ r y, (∑ α : κ_all, if projAll α r = y then pAll α else 0) =
      margRight γ_1role y :=
    qRole_mask_hmarg_all P b hq pFib pIdealFib S_mask pSeedRaw hpSeedRaw uRaw huRaw_eq γ_1role
      hγ1_right fibPosMarg hfibPos_prob hfibPos_eq hpIdeal_pos_eq pPerm (fun _ => rfl) ηDef freeDef
      posProb
      (fun π fs i ha η fr => by
        dsimp [posProb]
        by_cases h1 : ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true
        · exact ite_true_eq _ _ h1
        · exact absurd ha h1)
      (fun π fs i ha η fr => by
        dsimp [posProb]
        by_cases h1 : ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true
        · exact absurd h1 ha
        · exact ite_false_eq _ _ h1)
      pAll (fun _ => rfl) projAll (fun _ _ => rfl)
  have hq61_all := qRole_lift_eq61_ensemble T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq
    (fun fy => fy.2) (fun fy => S_mask (fy.1 (eRF fy.2).1)) γ_1role hγ1_prob hγ1_left
    pAll hpAll projAll hmarg_all
  dsimp only at hq61_all
  have hseed_marg : ∀ R_id R_tr : Fin b.1 → Fin 4 → Fin P.q,
      (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) = condRightDist γRaw R_id R_tr := by
    intro R_id R_tr
    have h1 : (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) =
        @Finset.sum ((Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q) ℝ _
          (@Finset.univ _ Pi.instFintype)
          (fun f => if f R_id = R_tr then pSeedRaw f else 0) :=
      fintype_sum_inst_congr (α := SeedRaw) inferInstance Pi.instFintype _
    have h2 : @Finset.sum ((Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q) ℝ _
          (@Finset.univ _ Pi.instFintype)
          (fun f => if f R_id = R_tr then pSeedRaw f else 0) =
        @Finset.sum ((Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q) ℝ _
          (@Finset.univ _ Pi.instFintype)
          (fun f => if f R_id = R_tr then ∏ R', condRightDist γRaw R' (f R') else 0) :=
      Finset.sum_congr rfl (fun f _ => by rw [hpSeed_eq f])
    exact h1.trans (h2.trans (prod_pi_eval_marginal (fun _ => Fin b.1 → Fin 4 → Fin P.q)
      (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr))
  have hprobe_all_ge := qRole_mask_hprobe_all_ge T P hm hn hr hq hqR b
    ⟨hD1_bnd.2.2.2.2.2.2.1, hD1_bnd.2.2.2.2.2.2.2.1⟩ pFib S_mask γ_1role hγ1_prob projAll
    (fun _ _ => rfl)
  have hprobe_exp_nn := qRole_mask_hprobe_exp_nn T P hm hn hr b pFib S_mask pSeedRaw hpSeedRaw
    pPerm hpPerm freeDef posProb hposProb
    (fun π fs i ha η fr => by
      dsimp [posProb]
      by_cases h1 : ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true
      · exact ite_true_eq _ _ h1
      · exact absurd ha h1)
    pAll (fun _ => rfl) projAll (fun _ _ => rfl)
  have hSbar_sum_eq := qRole_mask_hSbar_sum_eq P b hqR pRaw pFib pIdealFib S_mask γRaw hraw_cpl
    γFib hfib_cpl pSeedRaw hseed_marg hcondRaw uRaw huRaw_eq γ_1role hγ1_eq pAll projAll
    (fun _ _ => rfl) hmarg_all
  have herr_sum_all := qRole_mask_herr_sum_all P b γ_1role hγ1_prob hγ1_edits pAll projAll
    hmarg_all
  have hmix_bound := qRole_mask_hmix_bound T P b hb_pos s u hu0 hsu1 px pbuf pRaw pFib S_mask
    hraw_nn hH_px hfib_cpl.2.2 γ_1role hγ1_mask pAll hpAll projAll (fun _ _ => rfl) hq61_all
    hprobe_all_ge hprobe_exp_nn hSbar_sum_eq herr_sum_all
  have hu_mr : uRaw = margRight γRaw := by
    ext R_id; rw [huRaw_eq R_id, hraw_cpl.2.2.1 R_id]
  exact qRole_mask_hp_mask_var P hq32 b S_mask pRaw uRaw γRaw pSeedRaw hpSeedRaw hraw_cpl.2.1
    hcondRaw huRaw_eq hu_mr hseed_marg pPerm hpPerm (fun _ => rfl) posProb hposProb pAll
    (fun _ => rfl) p_mask hp_mask_eq hmix_bound

end QRoleMaskVar

end UMT2
