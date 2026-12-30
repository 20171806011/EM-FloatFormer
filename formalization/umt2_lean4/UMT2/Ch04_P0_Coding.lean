/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field

/-!
# UMT-2 Chapter 4 Part 0: Primitive Recursive Codecs & Shared Utilities
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 1: Primitive Recursive Codecs (`Nat`, `ℤ`, `ℚ`, `LossTable`, `PermTest`) -/

section CodecsAndPrimrec

lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)

lemma finset_sum_div {ι K : Type*} [DivisionSemiring K]
    (s : Finset ι) (f : ι → K) (a : K) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma finset_inf'_congr {α β : Type*} [SemilatticeInf β]
    {s t : Finset α} (hs : s.Nonempty) (ht : t.Nonempty) (hst : s = t)
    {f g : α → β} (h : ∀ a ∈ t, f a = g a) :
    s.inf' hs f = t.inf' ht g := by
  subst hst
  exact le_antisymm
    (Finset.le_inf' hs _ (fun a ha => by rw [← h a ha]; exact Finset.inf'_le f ha))
    (Finset.le_inf' hs _ (fun a ha => by rw [h a ha]; exact Finset.inf'_le g ha))

lemma rat_cast_finset_inf' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℚ) :
    s.inf' hs (fun a => (f a : ℝ)) = ((s.inf' hs f : ℚ) : ℝ) :=
  le_antisymm
    (by
      obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hs f
      rw [hmin]
      exact Finset.inf'_le _ ha)
    (Finset.le_inf' hs _ (fun a ha => by exact_mod_cast Finset.inf'_le f ha))

lemma bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

lemma list_map_eq_self {α : Type*} {L : List α} {f : α → α}
    (h : ∀ x ∈ L, f x = x) : L.map f = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y := by
  unfold log2
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

lemma primrec_to_compFn {f : ℕ → ℕ} (hf : Primrec f) :
    mathlibComputableModel.ComputableFn f :=
  hf.to_comp

lemma primrec_to_compPred1 {p : ℕ → Bool} (hp : Primrec p) :
    mathlibComputableModel.ComputablePred1 p :=
  hp.to_comp

lemma primrec_to_compPred2 {p : ℕ → ℕ → Bool} (hp : Primrec₂ p) :
    mathlibComputableModel.ComputablePred2 p :=
  hp.to_comp

lemma primrec_to_compPred3 {p : ℕ → ℕ → ℕ → Bool}
    (hp : Primrec (fun t : ℕ × ℕ × ℕ => p t.1 t.2.1 t.2.2)) :
    mathlibComputableModel.ComputablePred3 p :=
  hp.to_comp

lemma primrec_to_compPred4 {p : ℕ → ℕ → ℕ → ℕ → Bool}
    (hp : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => p t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    mathlibComputableModel.ComputablePred4 p :=
  hp.to_comp

/-- Inverse of `encodeNatList` via `Nat.unpair`. -/
def decodeNatList : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
      have _h : (Nat.unpair m).2 < m + 1 :=
        Nat.lt_succ_of_le (Nat.unpair_right_le m)
      (Nat.unpair m).1 :: decodeNatList (Nat.unpair m).2

@[simp]
lemma decodeNatList_zero : decodeNatList 0 = [] := by rw [decodeNatList]

lemma decodeNatList_succ (m : ℕ) :
    decodeNatList (m + 1) = (Nat.unpair m).1 :: decodeNatList (Nat.unpair m).2 := by
  rw [decodeNatList]

lemma decodeNatList_encodeNatList (xs : List ℕ) : decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => simp [encodeNatList, decodeNatList_zero]
  | cons x xs ih =>
    simp only [encodeNatList, decodeNatList_succ, Nat.unpair_pair, ih]

lemma encodeNatList_decodeNatList (n : ℕ) : encodeNatList (decodeNatList n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [encodeNatList, decodeNatList_zero]
    | succ m =>
      rw [decodeNatList_succ, encodeNatList, ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le m)),
        Nat.pair_unpair]

lemma primrec_encodeNatList : Primrec encodeNatList := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ × ℕ) =>
      Nat.pair p.1 p.2.2 + 1) :=
    Primrec.to₂ (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  refine (Primrec.list_rec Primrec.id (Primrec.const 0) hstep).of_eq (fun xs => ?_)
  dsimp
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodeNatList]
    exact congrArg (fun t => Nat.pair x t + 1) ih

lemma primrec_decodeNatList : Primrec decodeNatList := by
  let step : Unit → List (List ℕ) → Option (List ℕ) := fun _ L =>
    if L.length = 0 then some []
    else
      let m := L.length - 1
      some ((Nat.unpair m).1 :: (L[(Nat.unpair m).2]?.getD []))
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    have hlen : Primrec (fun p : Unit × List (List ℕ) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List (List ℕ) => p.2.length - 1) :=
      Primrec.nat_sub.comp hlen (Primrec.const 1)
    have hunp : Primrec (fun p : Unit × List (List ℕ) => Nat.unpair (p.2.length - 1)) :=
      Primrec.unpair.comp hm
    have hhead : Primrec (fun p : Unit × List (List ℕ) => (Nat.unpair (p.2.length - 1)).1) :=
      Primrec.fst.comp hunp
    have hidx : Primrec (fun p : Unit × List (List ℕ) => (Nat.unpair (p.2.length - 1)).2) :=
      Primrec.snd.comp hunp
    have hget : Primrec (fun p : Unit × List (List ℕ) =>
        (p.2[(Nat.unpair (p.2.length - 1)).2]?.getD [])) :=
      (Primrec.option_getD_default).comp (Primrec.list_getElem?.comp Primrec.snd hidx)
    have hcons : Primrec (fun p : Unit × List (List ℕ) =>
        some ((Nat.unpair (p.2.length - 1)).1 ::
          (p.2[(Nat.unpair (p.2.length - 1)).2]?.getD []))) :=
      Primrec.option_some.comp (Primrec.list_cons.comp hhead hget)
    exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
      (Primrec.const (some [])) hcons
  have H : ∀ (a : Unit) (n : ℕ),
      step a ((List.range n).map decodeNatList) = some (decodeNatList n) := by
    intro _ n
    cases n with
    | zero => simp [step]
    | succ m =>
      have hlen : ((List.range (m + 1)).map decodeNatList).length = m + 1 := by simp
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hlt : (Nat.unpair m).2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      dsimp [step]
      simp only [hlen, hne, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map,
        List.getElem?_range hlt, Option.map_some, Option.getD_some]
      rw [decodeNatList_succ]
  have h2 := Primrec.nat_strong_rec (fun (_ : Unit) n => decodeNatList n) hstep H
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Computable representation of a rational number `(isNeg, num, den)`. -/
abbrev RatRep := Bool × ℕ × ℕ

/-- Convert a `RatRep` to `ℚ`. -/
def ratRepToRat (r : RatRep) : ℚ :=
  if r.2.2 = 0 then 0
  else if r.1 then -((r.2.1 : ℚ) / (r.2.2 : ℚ))
  else (r.2.1 : ℚ) / (r.2.2 : ℚ)

/-- Canonical `RatRep` of a rational `q : ℚ`. -/
def ratToRatRep (q : ℚ) : RatRep :=
  (decide (q.num < 0), q.num.natAbs, q.den)

/-- Encode a `RatRep` identically to `encodeRat` when canonical. -/
def encodeRatRep (r : RatRep) : ℕ :=
  let intCode :=
    if r.1 then
      if r.2.1 = 0 then Nat.pair 0 0
      else Nat.pair 1 (r.2.1 - 1)
    else Nat.pair 0 r.2.1
  Nat.pair intCode r.2.2

/-- Check if a `RatRep` is in canonical reduced form matching `ℚ`. -/
def ratRepCanonical (r : RatRep) : Bool :=
  decide (0 < r.2.2) && decide (Nat.gcd r.2.1 r.2.2 = 1) &&
    (if r.2.1 = 0 then (!r.1) && decide (r.2.2 = 1) else true)

/-- Decode a natural number into `Option RatRep`, accepting only canonical `encodeRat` codes. -/
def decodeRatRep (n : ℕ) : Option RatRep :=
  let p := Nat.unpair n
  let ip := Nat.unpair p.1
  let r : RatRep :=
    if ip.1 = 0 then (false, ip.2, p.2)
    else if ip.1 = 1 then (true, ip.2 + 1, p.2)
    else (false, 0, 0)
  if (ip.1 = 0 ∨ ip.1 = 1) ∧ ratRepCanonical r then some r else none

lemma encodeRat_eq_encodeRatRep (q : ℚ) :
    encodeRat q = encodeRatRep (ratToRatRep q) := by
  unfold encodeRat encodeRatRep ratToRatRep
  cases hnum : q.num with
  | ofNat m =>
    have hnot : ¬ (Int.ofNat m < 0) := by rw [Int.ofNat_eq_natCast]; omega
    simp [encodeInt]
  | negSucc m =>
    have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    simp [hneg, encodeInt]

lemma ratRepToRat_ratToRatRep (q : ℚ) : ratRepToRat (ratToRatRep q) = q := by
  unfold ratRepToRat ratToRatRep
  have hden0 : q.den ≠ 0 := q.den_nz
  simp only [hden0, ↓reduceIte]
  cases hnum : q.num with
  | ofNat m =>
    have hnot : ¬ (Int.ofNat m < 0) := by rw [Int.ofNat_eq_natCast]; omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    conv_rhs => rw [← Rat.num_div_den q, hnum, Int.ofNat_eq_natCast]
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.cast_natCast]
  | negSucc m =>
    have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    simp only [hneg, decide_true, ↓reduceIte]
    conv_rhs => rw [← Rat.num_div_den q, hnum]
    have heq : (Int.negSucc m : ℚ) = -((Int.negSucc m).natAbs : ℚ) := by
      rw [Int.natAbs_negSucc, Int.negSucc_eq]
      push_cast
      ring
    rw [heq, neg_div]

lemma ratToRatRep_canonical (q : ℚ) : ratRepCanonical (ratToRatRep q) = true := by
  unfold ratRepCanonical ratToRatRep
  have hpos : 0 < q.den := q.den_pos
  have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  simp only [hpos, decide_true, hcop, Bool.true_and]
  by_cases h0 : q.num.natAbs = 0
  · have hq0 : q = 0 := by
      rw [← Rat.num_div_den q]
      have hnum0 : q.num = 0 := Int.natAbs_eq_zero.mp h0
      simp [hnum0]
    subst hq0
    simp
  · simp [h0]

lemma decodeRatRep_encodeRat (q : ℚ) :
    decodeRatRep (encodeRat q) = some (ratToRatRep q) := by
  unfold decodeRatRep encodeRat ratToRatRep
  simp only [Nat.unpair_pair]
  have hcan := ratToRatRep_canonical q
  cases hnum : q.num with
  | ofNat m =>
    have hnot : ¬ (Int.ofNat m < 0) := by rw [Int.ofNat_eq_natCast]; omega
    have hnotZ : ¬ ((m : ℤ) < 0) := by omega
    simp only [encodeInt, Nat.unpair_pair, ↓reduceIte, hnot, decide_false]
    have hcan' : ratRepCanonical (false, m, q.den) = true := by
      simpa [ratToRatRep, hnum, Int.ofNat_eq_natCast, hnotZ] using hcan
    simp [hcan']
  | negSucc m =>
    have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    simp only [encodeInt, Nat.unpair_pair, one_ne_zero, ↓reduceIte, hneg, decide_true,
      Int.natAbs_negSucc]
    have hcan' : ratRepCanonical (true, m + 1, q.den) = true := by
      simpa [ratToRatRep, hnum, hneg] using hcan
    simp [hcan']

lemma decodeRatRep_some_iff (n : ℕ) (r : RatRep) :
    decodeRatRep n = some r ↔ ratRepCanonical r = true ∧ ∃ q : ℚ,
      n = encodeRat q ∧ r = ratToRatRep q := by
  constructor
  · intro h
    unfold decodeRatRep at h
    dsimp only at h
    set p := Nat.unpair n
    set ip := Nat.unpair p.1
    change (if (ip.1 = 0 ∨ ip.1 = 1) ∧ ratRepCanonical
        (if ip.1 = 0 then (false, ip.2, p.2)
        else if ip.1 = 1 then (true, ip.2 + 1, p.2) else (false, 0, 0)) = true then
      some (if ip.1 = 0 then (false, ip.2, p.2)
        else if ip.1 = 1 then (true, ip.2 + 1, p.2) else (false, 0, 0))
      else none) = some r at h
    by_cases h0 : ip.1 = 0
    · simp only [h0, ↓reduceIte, true_or, true_and] at h
      by_cases hcan : ratRepCanonical (false, ip.2, p.2) = true
      · simp only [hcan, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hden0 : p.2 ≠ 0 := by
          unfold ratRepCanonical at hcan
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
          omega
        have hcop : Nat.gcd ip.2 p.2 = 1 := by
          unfold ratRepCanonical at hcan
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
          exact hcan.1.2
        let q : ℚ := ⟨(ip.2 : ℤ), p.2, hden0, hcop⟩
        refine ⟨hcan, q, ?_, ?_⟩
        · unfold encodeRat encodeInt
          have hqn : q.num = (ip.2 : ℤ) := rfl
          have hqd : q.den = p.2 := rfl
          rw [hqn, hqd]
          change n = Nat.pair (Nat.pair 0 ip.2) p.2
          have hip : Nat.pair 0 ip.2 = p.1 := by
            rw [← h0]
            exact Nat.pair_unpair p.1
          rw [hip]
          exact (Nat.pair_unpair n).symm
        · unfold ratToRatRep
          have hqn : q.num = (ip.2 : ℤ) := rfl
          have hqd : q.den = p.2 := rfl
          simp [hqn, hqd]
      · simp only [hcan] at h
        cases h
    · by_cases h1 : ip.1 = 1
      · have h0' : ¬ ((1 : ℕ) = 0) := by omega
        simp only [h1, h0', ↓reduceIte, or_true, true_and] at h
        by_cases hcan : ratRepCanonical (true, ip.2 + 1, p.2) = true
        · simp only [hcan, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hden0 : p.2 ≠ 0 := by
            unfold ratRepCanonical at hcan
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
            omega
          have hcop : Nat.gcd (ip.2 + 1) p.2 = 1 := by
            unfold ratRepCanonical at hcan
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
            exact hcan.1.2
          let q : ℚ := ⟨Int.negSucc ip.2, p.2, hden0, by simpa using hcop⟩
          refine ⟨hcan, q, ?_, ?_⟩
          · unfold encodeRat encodeInt
            have hqn : q.num = Int.negSucc ip.2 := rfl
            have hqd : q.den = p.2 := rfl
            rw [hqn, hqd]
            change n = Nat.pair (Nat.pair 1 ip.2) p.2
            have hip : Nat.pair 1 ip.2 = p.1 := by
              rw [← h1]
              exact Nat.pair_unpair p.1
            rw [hip]
            exact (Nat.pair_unpair n).symm
          · unfold ratToRatRep
            have hqn : q.num = Int.negSucc ip.2 := rfl
            have hqd : q.den = p.2 := rfl
            have hneg : Int.negSucc ip.2 < 0 := Int.negSucc_lt_zero ip.2
            simp [hqn, hqd, hneg]
        · simp only [hcan] at h
          cases h
      · simp only [h0, h1, ↓reduceIte, or_self, false_and] at h
        cases h
  · rintro ⟨_, q, rfl, rfl⟩
    exact decodeRatRep_encodeRat q

/-- Normalize an unreduced `(isNeg, num, den)` into canonical `RatRep`. -/
def normRatRep (isNeg : Bool) (num den : ℕ) : RatRep :=
  if den = 0 ∨ num = 0 then (false, 0, 1)
  else
    let g := Nat.gcd num den
    (isNeg, num / g, den / g)

lemma ratRepToRat_normRatRep (isNeg : Bool) (num den : ℕ) :
    ratRepToRat (normRatRep isNeg num den) = ratRepToRat (isNeg, num, den) := by
  unfold normRatRep ratRepToRat
  by_cases h0 : den = 0 ∨ num = 0
  · simp only [h0, ↓reduceIte]
    rcases h0 with hd | hn
    · simp [hd]
    · simp [hn]
  · push Not at h0
    rcases h0 with ⟨hd0, hn0⟩
    have hg_pos : 0 < Nat.gcd num den := Nat.gcd_pos_of_pos_left den (Nat.pos_of_ne_zero hn0)
    have hgd : Nat.gcd num den ∣ den := Nat.gcd_dvd_right num den
    have hgn : Nat.gcd num den ∣ num := Nat.gcd_dvd_left num den
    have hd_div_ne : den / Nat.gcd num den ≠ 0 := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hgd
      exact Nat.ne_of_gt (Nat.div_pos this hg_pos)
    simp only [hd0, hn0, or_self, ↓reduceIte, hd_div_ne]
    have heq : ((num / Nat.gcd num den : ℕ) : ℚ) / ((den / Nat.gcd num den : ℕ) : ℚ) =
        (num : ℚ) / (den : ℚ) := by
      have hgR : (Nat.gcd num den : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hdR : (den : ℚ) ≠ 0 := by exact_mod_cast hd0
      have hd_divR : ((den / Nat.gcd num den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd_div_ne
      rw [Nat.cast_div hgn hgR, Nat.cast_div hgd hgR]
      field_simp [hd_divR, hdR, hgR]
    cases isNeg <;> simp [heq]

lemma ratRepCanonical_normRatRep (isNeg : Bool) (num den : ℕ) :
    ratRepCanonical (normRatRep isNeg num den) = true := by
  unfold normRatRep ratRepCanonical
  by_cases h0 : den = 0 ∨ num = 0
  · simp [h0]
  · push Not at h0
    rcases h0 with ⟨hd0, hn0⟩
    have hg_pos : 0 < Nat.gcd num den := Nat.gcd_pos_of_pos_left den (Nat.pos_of_ne_zero hn0)
    have hgd : Nat.gcd num den ∣ den := Nat.gcd_dvd_right num den
    have hgn : Nat.gcd num den ∣ num := Nat.gcd_dvd_left num den
    have hd_pos : 0 < den / Nat.gcd num den :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hgd) hg_pos
    have hn_pos : 0 < num / Nat.gcd num den :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hgn) hg_pos
    have hcop : Nat.gcd (num / Nat.gcd num den) (den / Nat.gcd num den) = 1 :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    simp [hd0, hn0, hd_pos, hcop, hn_pos.ne']

/-- Exact `RatRep` addition, subtraction, multiplication, division, power, and comparison. -/
def ratRepAdd (a b : RatRep) : RatRep :=
  let da := if a.2.2 = 0 then 1 else a.2.2
  let db := if b.2.2 = 0 then 1 else b.2.2
  let na := if a.2.2 = 0 then 0 else a.2.1
  let nb := if b.2.2 = 0 then 0 else b.2.1
  let t1 := na * db
  let t2 := nb * da
  if a.1 = b.1 then normRatRep a.1 (t1 + t2) (da * db)
  else if t1 ≤ t2 then normRatRep b.1 (t2 - t1) (da * db)
  else normRatRep a.1 (t1 - t2) (da * db)

def ratRepNeg (a : RatRep) : RatRep :=
  normRatRep (!a.1) a.2.1 a.2.2

def ratRepSub (a b : RatRep) : RatRep :=
  ratRepAdd a (ratRepNeg b)

def ratRepMul (a b : RatRep) : RatRep :=
  let da := if a.2.2 = 0 then 1 else a.2.2
  let db := if b.2.2 = 0 then 1 else b.2.2
  let na := if a.2.2 = 0 then 0 else a.2.1
  let nb := if b.2.2 = 0 then 0 else b.2.1
  normRatRep (xor a.1 b.1) (na * nb) (da * db)

def ratRepDiv (a b : RatRep) : RatRep :=
  if b.2.1 = 0 ∨ b.2.2 = 0 then (false, 0, 1)
  else ratRepMul a (b.1, b.2.2, b.2.1)

def ratRepPow (a : RatRep) (n : ℕ) : RatRep :=
  let da := if a.2.2 = 0 then 1 else a.2.2
  let na := if a.2.2 = 0 then 0 else a.2.1
  normRatRep (a.1 && decide (n % 2 = 1)) (na ^ n) (da ^ n)

def ratRepLe (a b : RatRep) : Bool :=
  let da := if a.2.2 = 0 then 1 else a.2.2
  let db := if b.2.2 = 0 then 1 else b.2.2
  let na := if a.2.2 = 0 then 0 else a.2.1
  let nb := if b.2.2 = 0 then 0 else b.2.1
  if na = 0 ∧ nb = 0 then true
  else if a.1 then
    if b.1 then decide (nb * da ≤ na * db)
    else true
  else
    if b.1 then decide (na = 0 ∧ nb = 0)
    else decide (na * db ≤ nb * da)

def ratRepLt (a b : RatRep) : Bool :=
  ratRepLe a b && !(ratRepLe b a)

lemma ratRepToRat_add (a b : RatRep) :
    ratRepToRat (ratRepAdd a b) = ratRepToRat a + ratRepToRat b := by
  unfold ratRepAdd
  by_cases ha : a.2.2 = 0 <;> by_cases hb : b.2.2 = 0
  · simp only [ha, hb, ↓reduceIte, le_refl]
    split_ifs <;> simp only [ratRepToRat_normRatRep] <;> simp [ratRepToRat, ha, hb]
  · simp only [ha, hb, ↓reduceIte, zero_mul, one_mul, Nat.zero_le, Nat.sub_zero]
    by_cases heq : a.1 = b.1
    · simp only [heq, ↓reduceIte, ratRepToRat_normRatRep]
      simp [ratRepToRat, ha, hb]
    · simp only [heq, ↓reduceIte, ratRepToRat_normRatRep]
      simp [ratRepToRat, ha, hb]
  · simp only [ha, hb, ↓reduceIte, zero_mul, mul_one, Nat.add_zero, Nat.sub_zero]
    by_cases heq : a.1 = b.1
    · simp only [heq, ↓reduceIte, ratRepToRat_normRatRep]
      simp [ratRepToRat, ha, hb, heq]
    · simp only [heq, ↓reduceIte]
      by_cases ha0 : a.2.1 = 0
      · simp only [ha0, le_refl, ↓reduceIte, Nat.sub_self, ratRepToRat_normRatRep]
        unfold ratRepToRat
        simp [ha, hb, ha0]
      · have hnot : ¬ (a.2.1 ≤ 0) := by omega
        simp only [hnot, ↓reduceIte, ratRepToRat_normRatRep]
        unfold ratRepToRat
        simp [ha, hb]
  · have haQ : (a.2.2 : ℚ) ≠ 0 := by exact_mod_cast ha
    have hbQ : (b.2.2 : ℚ) ≠ 0 := by exact_mod_cast hb
    have hab0 : a.2.2 * b.2.2 ≠ 0 := Nat.mul_ne_zero ha hb
    simp only [ha, hb, ↓reduceIte]
    cases ha1 : a.1 <;> cases hb1 : b.1
    · simp only [↓reduceIte, ratRepToRat_normRatRep]
      unfold ratRepToRat
      simp only [ha, hb, hab0, ha1, hb1, Bool.false_eq_true, ↓reduceIte]
      push_cast
      rw [div_add_div _ _ haQ hbQ]
      congr 1
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hle : a.2.1 * b.2.2 ≤ b.2.1 * a.2.2
      · simp only [hle, ↓reduceIte, ratRepToRat_normRatRep]
        unfold ratRepToRat
        simp only [ha, hb, hab0, ha1, hb1, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub hle]
        push_cast
        rw [← sub_eq_add_neg, div_sub_div _ _ haQ hbQ]
        ring
      · have hgt : b.2.1 * a.2.2 ≤ a.2.1 * b.2.2 := Nat.le_of_not_le hle
        simp only [hle, ↓reduceIte, ratRepToRat_normRatRep]
        unfold ratRepToRat
        simp only [ha, hb, hab0, ha1, hb1, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub hgt]
        push_cast
        rw [← sub_eq_add_neg, div_sub_div _ _ haQ hbQ]
        congr 1
        ring
    · simp only [Bool.true_eq_false, ↓reduceIte]
      by_cases hle : a.2.1 * b.2.2 ≤ b.2.1 * a.2.2
      · simp only [hle, ↓reduceIte, ratRepToRat_normRatRep]
        unfold ratRepToRat
        simp only [ha, hb, hab0, ha1, hb1, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub hle]
        push_cast
        rw [add_comm, ← sub_eq_add_neg, div_sub_div _ _ hbQ haQ]
        congr 1 <;> ring
      · have hgt : b.2.1 * a.2.2 ≤ a.2.1 * b.2.2 := Nat.le_of_not_le hle
        simp only [hle, ↓reduceIte, ratRepToRat_normRatRep]
        unfold ratRepToRat
        simp only [ha, hb, hab0, ha1, hb1, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub hgt]
        push_cast
        rw [add_comm, ← sub_eq_add_neg, div_sub_div _ _ hbQ haQ, mul_comm (b.2.2 : ℚ) a.2.2]
        ring
    · simp only [↓reduceIte, ratRepToRat_normRatRep]
      unfold ratRepToRat
      simp only [ha, hb, hab0, ha1, hb1, ↓reduceIte]
      push_cast
      rw [← neg_add, div_add_div _ _ haQ hbQ]
      congr 1
      congr 1
      ring

lemma ratRepToRat_neg (a : RatRep) :
    ratRepToRat (ratRepNeg a) = -ratRepToRat a := by
  unfold ratRepNeg
  rw [ratRepToRat_normRatRep]
  unfold ratRepToRat
  by_cases ha : a.2.2 = 0
  · simp [ha]
  · cases a.1 <;> simp [ha]

lemma ratRepToRat_sub (a b : RatRep) :
    ratRepToRat (ratRepSub a b) = ratRepToRat a - ratRepToRat b := by
  rw [ratRepSub, ratRepToRat_add, ratRepToRat_neg, sub_eq_add_neg]

lemma ratRepToRat_mul (a b : RatRep) :
    ratRepToRat (ratRepMul a b) = ratRepToRat a * ratRepToRat b := by
  unfold ratRepMul
  rw [ratRepToRat_normRatRep]
  unfold ratRepToRat
  by_cases ha : a.2.2 = 0 <;> by_cases hb : b.2.2 = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · have haQ : (a.2.2 : ℚ) ≠ 0 := by exact_mod_cast ha
    have hbQ : (b.2.2 : ℚ) ≠ 0 := by exact_mod_cast hb
    simp only [ha, hb, ↓reduceIte, Nat.mul_eq_zero, or_self, Nat.cast_mul]
    cases a.1 <;> cases b.1 <;> simp <;> ring

lemma ratRepToRat_div (a b : RatRep) :
    ratRepToRat (ratRepDiv a b) = ratRepToRat a / ratRepToRat b := by
  unfold ratRepDiv
  by_cases hb : b.2.1 = 0 ∨ b.2.2 = 0
  · simp only [hb, ↓reduceIte]
    have h0 : ratRepToRat b = 0 := by
      unfold ratRepToRat
      rcases hb with h | h <;> simp [h]
    rw [h0, div_zero]
    simp [ratRepToRat]
  · push Not at hb
    rcases hb with ⟨hb1, hb2⟩
    simp only [hb1, hb2, or_self, ↓reduceIte, ratRepToRat_mul]
    unfold ratRepToRat
    simp only [hb2, hb1, ↓reduceIte]
    cases b.1 <;> simp [div_eq_mul_inv]

lemma ratRepToRat_pow (a : RatRep) (n : ℕ) :
    ratRepToRat (ratRepPow a n) = ratRepToRat a ^ n := by
  unfold ratRepPow
  rw [ratRepToRat_normRatRep]
  unfold ratRepToRat
  by_cases ha : a.2.2 = 0
  · simp only [ha, ↓reduceIte, one_pow]
    cases n with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  · have hapow : a.2.2 ^ n ≠ 0 := pow_ne_zero n ha
    simp only [ha, ↓reduceIte, hapow, Nat.cast_pow]
    cases ha1 : a.1
    · simp [div_pow]
    · simp only [Bool.true_and, decide_eq_true_eq]
      split_ifs with hodd
      · rw [neg_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_mul, div_pow]
      · have hev : n % 2 = 0 := by omega
        rw [neg_pow, Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul, div_pow]

lemma ratRepLe_iff (a b : RatRep) :
    ratRepLe a b = true ↔ ratRepToRat a ≤ ratRepToRat b := by
  unfold ratRepLe ratRepToRat
  by_cases ha : a.2.2 = 0 <;> by_cases hb : b.2.2 = 0
  · simp [ha, hb]
  · have hb_pos : (0 : ℚ) < (b.2.2 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    simp only [ha, hb, ↓reduceIte]
    cases hb1 : b.1
    · simp [div_nonneg]
    · by_cases hb0 : b.2.1 = 0
      · simp [hb0]
      · have hb0Q : (0 : ℚ) < (b.2.1 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
        have hlt : -((b.2.1 : ℚ) / (b.2.2 : ℚ)) < 0 := neg_lt_zero.mpr (div_pos hb0Q hb_pos)
        have hb_not : ¬(b.2.1 ≤ 0) := by omega
        cases a.1 <;> simp [hb0, hb_not, not_le.mpr hlt]
  · have ha_pos : (0 : ℚ) < (a.2.2 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    simp only [ha, hb, ↓reduceIte]
    cases ha1 : a.1
    · by_cases ha0 : a.2.1 = 0
      · simp [ha0]
      · have ha0Q : (0 : ℚ) < (a.2.1 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
        have hgt : (0 : ℚ) < (a.2.1 : ℚ) / (a.2.2 : ℚ) := div_pos ha0Q ha_pos
        have ha_not : ¬(a.2.1 ≤ 0) := by omega
        cases b.1 <;> simp [ha0, ha_not, not_le.mpr hgt]
    · simp [div_nonneg]
  · have ha_pos : (0 : ℚ) < (a.2.2 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hb_pos : (0 : ℚ) < (b.2.2 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    simp only [ha, hb, ↓reduceIte]
    by_cases h0 : a.2.1 = 0 ∧ b.2.1 = 0
    · simp [h0]
    · cases ha1 : a.1 <;> cases hb1 : b.1
      · simp only [h0, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
        rw [div_le_div_iff₀ ha_pos hb_pos]
        norm_cast
      · simp only [h0, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
        constructor
        · intro h; exact h.elim
        · intro h
          have hnn : 0 ≤ (a.2.1 : ℚ) / (a.2.2 : ℚ) := div_nonneg (Nat.cast_nonneg _) ha_pos.le
          have hnp : -((b.2.1 : ℚ) / (b.2.2 : ℚ)) ≤ 0 :=
            neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hb_pos.le)
          have ha0 : (a.2.1 : ℚ) / (a.2.2 : ℚ) = 0 := by linarith
          have hb0 : (b.2.1 : ℚ) / (b.2.2 : ℚ) = 0 := by linarith
          have ha1' : a.2.1 = 0 := by
            have := (div_eq_zero_iff.mp ha0).resolve_right ha_pos.ne'
            exact_mod_cast this
          have hb1' : b.2.1 = 0 := by
            have := (div_eq_zero_iff.mp hb0).resolve_right hb_pos.ne'
            exact_mod_cast this
          exact h0 ⟨ha1', hb1'⟩
      · simp only [h0, ↓reduceIte, Bool.false_eq_true]
        have h1 : -((a.2.1 : ℚ) / (a.2.2 : ℚ)) ≤ 0 :=
          neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) ha_pos.le)
        have h2 : 0 ≤ (b.2.1 : ℚ) / (b.2.2 : ℚ) := div_nonneg (Nat.cast_nonneg _) hb_pos.le
        exact iff_of_true trivial (le_trans h1 h2)
      · simp only [h0, ↓reduceIte, decide_eq_true_eq, neg_le_neg_iff]
        rw [div_le_div_iff₀ hb_pos ha_pos]
        norm_cast

lemma ratRepLt_iff (a b : RatRep) :
    ratRepLt a b = true ↔ ratRepToRat a < ratRepToRat b := by
  unfold ratRepLt
  rw [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hle, hnot⟩
    rw [ratRepLe_iff] at hle
    refine lt_of_le_of_ne hle (fun heq => ?_)
    have htrue : ratRepLe b a = true := (ratRepLe_iff b a).mpr heq.symm.le
    rw [htrue] at hnot
    cases hnot
  · intro hlt
    refine ⟨(ratRepLe_iff a b).mpr hlt.le, ?_⟩
    cases hba : ratRepLe b a
    · rfl
    · have hle : ratRepToRat b ≤ ratRepToRat a := (ratRepLe_iff b a).mp hba
      exact False.elim (not_le_of_gt hlt hle)

lemma primrec_encodeRatRep : Primrec encodeRatRep := by
  unfold encodeRatRep
  have hs : Primrec (fun r : RatRep => r.1) := Primrec.fst
  have hn : Primrec (fun r : RatRep => r.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun r : RatRep => r.2.2) := Primrec.snd.comp Primrec.snd
  have hneg : Primrec (fun r : RatRep =>
      if r.2.1 = 0 then Nat.pair 0 0 else Nat.pair 1 (r.2.1 - 1)) :=
    Primrec.ite (Primrec.eq.comp hn (Primrec.const 0))
      (Primrec.const (Nat.pair 0 0))
      (Primrec₂.natPair.comp (Primrec.const 1) (Primrec.nat_sub.comp hn (Primrec.const 1)))
  have hint : Primrec (fun r : RatRep =>
      if r.1 then (if r.2.1 = 0 then Nat.pair 0 0 else Nat.pair 1 (r.2.1 - 1))
      else Nat.pair 0 r.2.1) :=
    Primrec.ite (Primrec.eq.comp hs (Primrec.const true)) hneg
      (Primrec₂.natPair.comp (Primrec.const 0) hn)
  exact Primrec₂.natPair.comp hint hd

lemma primrec_nat_gcd : Primrec₂ Nat.gcd := by
  let f : ℕ × ℕ → ℕ := fun p =>
    if p.1 = 0 ∧ p.2 = 0 then 0
    else (p.1 + p.2).findGreatest (fun d => 0 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0)
  have hrel : PrimrecRel (fun (p : ℕ × ℕ) (d : ℕ) =>
      0 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0) :=
    PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
      (PrimrecPred.and
        (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0))
        (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0)))
  have hf : Primrec f :=
    Primrec.ite
      (PrimrecPred.and (Primrec.eq.comp Primrec.fst (Primrec.const 0))
        (Primrec.eq.comp Primrec.snd (Primrec.const 0)))
      (Primrec.const 0)
      (Primrec.nat_findGreatest (Primrec.nat_add.comp Primrec.fst Primrec.snd) hrel)
  refine Primrec₂.mk (hf.of_eq fun p => ?_)
  dsimp [f]
  by_cases h0 : p.1 = 0 ∧ p.2 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < p.1 ∨ 0 < p.2 := by omega
    have hg_pos : 0 < Nat.gcd p.1 p.2 := by
      rcases hpos with h1 | h2
      · exact Nat.gcd_pos_of_pos_left p.2 h1
      · exact Nat.gcd_pos_of_pos_right p.1 h2
    have hg_le : Nat.gcd p.1 p.2 ≤ p.1 + p.2 := by
      rcases hpos with h1 | h2
      · exact le_trans (Nat.le_of_dvd h1 (Nat.gcd_dvd_left p.1 p.2)) (Nat.le_add_right _ _)
      · exact le_trans (Nat.le_of_dvd h2 (Nat.gcd_dvd_right p.1 p.2)) (Nat.le_add_left _ _)
    have hg_prop : 0 < Nat.gcd p.1 p.2 ∧ p.1 % Nat.gcd p.1 p.2 = 0 ∧
        p.2 % Nat.gcd p.1 p.2 = 0 :=
      ⟨hg_pos, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩
    refine le_antisymm ?_ (Nat.le_findGreatest hg_le hg_prop)
    have hspec : 0 < (p.1 + p.2).findGreatest (fun d => 0 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0) ∧
        p.1 % (p.1 + p.2).findGreatest (fun d => 0 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0) = 0 ∧
        p.2 % (p.1 + p.2).findGreatest (fun d => 0 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0) = 0 :=
      Nat.findGreatest_spec (P := fun d => 0 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0) hg_le hg_prop
    rcases hspec with ⟨hfd_pos, hfd1, hfd2⟩
    exact Nat.le_of_dvd hg_pos
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hfd1) (Nat.dvd_of_mod_eq_zero hfd2))

lemma primrec_ratRepCanonical : Primrec ratRepCanonical := by
  unfold ratRepCanonical
  have hs : Primrec (fun r : RatRep => r.1) := Primrec.fst
  have hn : Primrec (fun r : RatRep => r.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun r : RatRep => r.2.2) := Primrec.snd.comp Primrec.snd
  have h1 : Primrec (fun r : RatRep => decide (0 < r.2.2)) :=
    (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hd
  have h2 : Primrec (fun r : RatRep => decide (Nat.gcd r.2.1 r.2.2 = 1)) :=
    (PrimrecRel.decide Primrec.eq).comp
      (primrec_nat_gcd.comp hn hd) (Primrec.const 1)
  have h3 : Primrec (fun r : RatRep =>
      if r.2.1 = 0 then (!r.1) && decide (r.2.2 = 1) else true) :=
    Primrec.ite (Primrec.eq.comp hn (Primrec.const 0))
      (Primrec.and.comp (Primrec.not.comp hs)
        ((PrimrecRel.decide Primrec.eq).comp hd (Primrec.const 1)))
      (Primrec.const true)
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

lemma primrec_decodeRatRep : Primrec decodeRatRep := by
  unfold decodeRatRep
  have hp : Primrec (fun n : ℕ => Nat.unpair n) := Primrec.unpair
  have hip : Primrec (fun n : ℕ => Nat.unpair (Nat.unpair n).1) :=
    Primrec.unpair.comp (Primrec.fst.comp hp)
  have hr : Primrec (fun n : ℕ =>
      let p := Nat.unpair n
      let ip := Nat.unpair p.1
      if ip.1 = 0 then ((false, ip.2, p.2) : RatRep)
      else if ip.1 = 1 then (true, ip.2 + 1, p.2)
      else (false, 0, 0)) := by
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hip) (Primrec.const 0))
      (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.snd.comp hip) (Primrec.snd.comp hp))) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hip) (Primrec.const 1))
      (Primrec.pair (Primrec.const true)
        (Primrec.pair (Primrec.succ.comp (Primrec.snd.comp hip)) (Primrec.snd.comp hp)))
      (Primrec.const ((false, 0, 0) : RatRep))
  have hcond : PrimrecPred (fun n : ℕ =>
      let p := Nat.unpair n
      let ip := Nat.unpair p.1
      let r : RatRep :=
        if ip.1 = 0 then (false, ip.2, p.2)
        else if ip.1 = 1 then (true, ip.2 + 1, p.2)
        else (false, 0, 0)
      (ip.1 = 0 ∨ ip.1 = 1) ∧ ratRepCanonical r = true) :=
    PrimrecPred.and
      (PrimrecPred.or (Primrec.eq.comp (Primrec.fst.comp hip) (Primrec.const 0))
        (Primrec.eq.comp (Primrec.fst.comp hip) (Primrec.const 1)))
      (Primrec.eq.comp (primrec_ratRepCanonical.comp hr) (Primrec.const true))
  exact Primrec.ite hcond (Primrec.option_some.comp hr) (Primrec.const none)

lemma primrec_normRatRep :
    Primrec (fun p : Bool × ℕ × ℕ => normRatRep p.1 p.2.1 p.2.2) := by
  unfold normRatRep
  have hs : Primrec (fun p : Bool × ℕ × ℕ => p.1) := Primrec.fst
  have hn : Primrec (fun p : Bool × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun p : Bool × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hg : Primrec (fun p : Bool × ℕ × ℕ => Nat.gcd p.2.1 p.2.2) := primrec_nat_gcd.comp hn hd
  refine Primrec.ite
    (PrimrecPred.or (Primrec.eq.comp hd (Primrec.const 0))
      (Primrec.eq.comp hn (Primrec.const 0)))
    (Primrec.const ((false, 0, 1) : RatRep))
    (Primrec.pair hs (Primrec.pair (Primrec.nat_div.comp hn hg) (Primrec.nat_div.comp hd hg)))

lemma primrec_ratRepAdd : Primrec₂ ratRepAdd := by
  refine Primrec₂.mk ?_
  have ha1 : Primrec (fun p : RatRep × RatRep => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb1 : Primrec (fun p : RatRep × RatRep => p.2.1) := Primrec.fst.comp Primrec.snd
  have han : Primrec (fun p : RatRep × RatRep => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have had : Primrec (fun p : RatRep × RatRep => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hbn : Primrec (fun p : RatRep × RatRep => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbd : Primrec (fun p : RatRep × RatRep => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hda : Primrec (fun p : RatRep × RatRep => if p.1.2.2 = 0 then 1 else p.1.2.2) :=
    Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 1) had
  have hdb : Primrec (fun p : RatRep × RatRep => if p.2.2.2 = 0 then 1 else p.2.2.2) :=
    Primrec.ite (Primrec.eq.comp hbd (Primrec.const 0)) (Primrec.const 1) hbd
  have hna : Primrec (fun p : RatRep × RatRep => if p.1.2.2 = 0 then 0 else p.1.2.1) :=
    Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 0) han
  have hnb : Primrec (fun p : RatRep × RatRep => if p.2.2.2 = 0 then 0 else p.2.2.1) :=
    Primrec.ite (Primrec.eq.comp hbd (Primrec.const 0)) (Primrec.const 0) hbn
  have ht1 : Primrec (fun p : RatRep × RatRep =>
      (if p.1.2.2 = 0 then 0 else p.1.2.1) * (if p.2.2.2 = 0 then 1 else p.2.2.2)) :=
    Primrec.nat_mul.comp hna hdb
  have ht2 : Primrec (fun p : RatRep × RatRep =>
      (if p.2.2.2 = 0 then 0 else p.2.2.1) * (if p.1.2.2 = 0 then 1 else p.1.2.2)) :=
    Primrec.nat_mul.comp hnb hda
  have hden : Primrec (fun p : RatRep × RatRep =>
      (if p.1.2.2 = 0 then 1 else p.1.2.2) * (if p.2.2.2 = 0 then 1 else p.2.2.2)) :=
    Primrec.nat_mul.comp hda hdb
  refine (Primrec.ite (Primrec.eq.comp ha1 hb1)
    (primrec_normRatRep.comp (Primrec.pair ha1
      (Primrec.pair (Primrec.nat_add.comp ht1 ht2) hden)))
    (Primrec.ite (Primrec.nat_le.comp ht1 ht2)
      (primrec_normRatRep.comp (Primrec.pair hb1
        (Primrec.pair (Primrec.nat_sub.comp ht2 ht1) hden)))
      (primrec_normRatRep.comp (Primrec.pair ha1
        (Primrec.pair (Primrec.nat_sub.comp ht1 ht2) hden))))).of_eq ?_
  intro p
  rfl

lemma primrec_ratRepNeg : Primrec ratRepNeg :=
  primrec_normRatRep.comp (Primrec.pair (Primrec.not.comp Primrec.fst) Primrec.snd)

lemma primrec_ratRepSub : Primrec₂ ratRepSub :=
  primrec_ratRepAdd.comp₂ Primrec₂.left (primrec_ratRepNeg.comp₂ Primrec₂.right)

lemma primrec_ratRepMul : Primrec₂ ratRepMul := by
  refine Primrec₂.mk ?_
  have ha1 : Primrec (fun p : RatRep × RatRep => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb1 : Primrec (fun p : RatRep × RatRep => p.2.1) := Primrec.fst.comp Primrec.snd
  have han : Primrec (fun p : RatRep × RatRep => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have had : Primrec (fun p : RatRep × RatRep => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hbn : Primrec (fun p : RatRep × RatRep => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbd : Primrec (fun p : RatRep × RatRep => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hda := Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 1) had
  have hdb := Primrec.ite (Primrec.eq.comp hbd (Primrec.const 0)) (Primrec.const 1) hbd
  have hna := Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 0) han
  have hnb := Primrec.ite (Primrec.eq.comp hbd (Primrec.const 0)) (Primrec.const 0) hbn
  have hxor : Primrec (fun p : RatRep × RatRep => xor p.1.1 p.2.1) :=
    (Primrec.dom_bool₂ xor).comp ha1 hb1
  exact (primrec_normRatRep.comp (Primrec.pair hxor
    (Primrec.pair (Primrec.nat_mul.comp hna hnb) (Primrec.nat_mul.comp hda hdb)))).of_eq
    (fun _ => rfl)

lemma primrec_ratRepDiv : Primrec₂ ratRepDiv := by
  refine Primrec₂.mk ?_
  have hbn : Primrec (fun p : RatRep × RatRep => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbd : Primrec (fun p : RatRep × RatRep => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb1 : Primrec (fun p : RatRep × RatRep => p.2.1) := Primrec.fst.comp Primrec.snd
  exact (Primrec.ite
    (PrimrecPred.or (Primrec.eq.comp hbn (Primrec.const 0))
      (Primrec.eq.comp hbd (Primrec.const 0)))
    (Primrec.const ((false, 0, 1) : RatRep))
    (primrec_ratRepMul.comp Primrec.fst (Primrec.pair hb1 (Primrec.pair hbd hbn)))).of_eq
    (fun _ => rfl)

lemma primrec_ratRepPow : Primrec₂ ratRepPow := by
  refine Primrec₂.mk ?_
  have ha1 : Primrec (fun p : RatRep × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have han : Primrec (fun p : RatRep × ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have had : Primrec (fun p : RatRep × ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hda := Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 1) had
  have hna := Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 0) han
  have hodd : Primrec (fun p : RatRep × ℕ => decide (p.2 % 2 = 1)) :=
    (PrimrecRel.decide Primrec.eq).comp
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1)
  exact (primrec_normRatRep.comp (Primrec.pair (Primrec.and.comp ha1 hodd)
    (Primrec.pair (primrec_nat_pow.comp hna Primrec.snd)
      (primrec_nat_pow.comp hda Primrec.snd)))).of_eq (fun _ => rfl)

lemma primrec_ratRepLe : Primrec₂ ratRepLe := by
  refine Primrec₂.mk ?_
  have ha1 : Primrec (fun p : RatRep × RatRep => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb1 : Primrec (fun p : RatRep × RatRep => p.2.1) := Primrec.fst.comp Primrec.snd
  have han : Primrec (fun p : RatRep × RatRep => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have had : Primrec (fun p : RatRep × RatRep => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hbn : Primrec (fun p : RatRep × RatRep => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbd : Primrec (fun p : RatRep × RatRep => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hda := Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 1) had
  have hdb := Primrec.ite (Primrec.eq.comp hbd (Primrec.const 0)) (Primrec.const 1) hbd
  have hna := Primrec.ite (Primrec.eq.comp had (Primrec.const 0)) (Primrec.const 0) han
  have hnb := Primrec.ite (Primrec.eq.comp hbd (Primrec.const 0)) (Primrec.const 0) hbn
  have hz : PrimrecPred (fun p : RatRep × RatRep =>
      (if p.1.2.2 = 0 then 0 else p.1.2.1) = 0 ∧
      (if p.2.2.2 = 0 then 0 else p.2.2.1) = 0) :=
    PrimrecPred.and (Primrec.eq.comp hna (Primrec.const 0)) (Primrec.eq.comp hnb (Primrec.const 0))
  have hle1 : Primrec (fun p : RatRep × RatRep =>
      decide ((if p.2.2.2 = 0 then 0 else p.2.2.1) * (if p.1.2.2 = 0 then 1 else p.1.2.2) ≤
        (if p.1.2.2 = 0 then 0 else p.1.2.1) * (if p.2.2.2 = 0 then 1 else p.2.2.2))) :=
    (PrimrecRel.decide Primrec.nat_le).comp
      (Primrec.nat_mul.comp hnb hda) (Primrec.nat_mul.comp hna hdb)
  have hle2 : Primrec (fun p : RatRep × RatRep =>
      decide ((if p.1.2.2 = 0 then 0 else p.1.2.1) * (if p.2.2.2 = 0 then 1 else p.2.2.2) ≤
        (if p.2.2.2 = 0 then 0 else p.2.2.1) * (if p.1.2.2 = 0 then 1 else p.1.2.2))) :=
    (PrimrecRel.decide Primrec.nat_le).comp
      (Primrec.nat_mul.comp hna hdb) (Primrec.nat_mul.comp hnb hda)
  have hdec0 : Primrec (fun p : RatRep × RatRep =>
      decide ((if p.1.2.2 = 0 then 0 else p.1.2.1) = 0 ∧
        (if p.2.2.2 = 0 then 0 else p.2.2.1) = 0)) :=
    (PrimrecPred.decide hz)
  refine (Primrec.ite hz (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp ha1 (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp hb1 (Primrec.const true)) hle1 (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp hb1 (Primrec.const true)) hdec0 hle2))).of_eq
    (fun _ => rfl)

lemma primrec_ratRepLt : Primrec₂ ratRepLt :=
  Primrec₂.mk (Primrec.and.comp (primrec_ratRepLe.comp Primrec.fst Primrec.snd)
    (Primrec.not.comp (primrec_ratRepLe.comp Primrec.snd Primrec.fst)))

/-- Decoded representation of a `LossTable` as `(X, Q, A, entries)`. -/
abbrev LossTableData := ℕ × ℕ × ℕ × List RatRep

/-- Decode a list of natural numbers via `decodeRatRep`. -/
def decodeRatList : List ℕ → Option (List RatRep)
  | [] => some []
  | n :: ns =>
    match decodeRatRep n, decodeRatList ns with
    | some r, some rs => some (r :: rs)
    | _, _ => none

lemma primrec_decodeRatList : Primrec decodeRatList := by
  let Q := List ℕ × ℕ × List ℕ × Option (List RatRep)
  have hd : Primrec (fun p : Q => decodeRatRep p.2.1) :=
    primrec_decodeRatRep.comp (Primrec.fst.comp Primrec.snd)
  have hrec : Primrec (fun p : Q => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hinner2 : Primrec₂ (fun (q : Q × RatRep) (rs : List RatRep) =>
      (some (q.2 :: rs) : Option (List RatRep))) :=
    Primrec₂.mk (Primrec.option_some.comp
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hinner1_raw : Primrec _ :=
    Primrec.option_casesOn (hrec.comp Primrec.fst)
      (Primrec.const (none : Option (List RatRep))) hinner2
  have hinner1 : Primrec₂ (fun (p : Q) (r : RatRep) =>
      match p.2.2.2 with
      | some rs => some (r :: rs)
      | none => (none : Option (List RatRep))) :=
    Primrec₂.mk (hinner1_raw.of_eq (fun q => by cases q.1.2.2.2 <;> rfl))
  have hstep_raw : Primrec _ :=
    Primrec.option_casesOn hd (Primrec.const (none : Option (List RatRep))) hinner1
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ × Option (List RatRep)) =>
      match decodeRatRep p.1, p.2.2 with
      | some r, some rs => some (r :: rs)
      | _, _ => (none : Option (List RatRep))) :=
    Primrec₂.mk (hstep_raw.of_eq (fun p => by
      dsimp only
      cases decodeRatRep p.2.1 <;> cases p.2.2.2 <;> rfl))
  refine (Primrec.list_rec Primrec.id (Primrec.const (some [])) hstep).of_eq (fun ns => ?_)
  dsimp
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [decodeRatList, ih]
    rfl

/-- Check validity of `(X, Q, A, entries)` as a `LossTable` encoding. -/
def validLossTableData (d : LossTableData) : Bool :=
  let X := d.1
  let Q := d.2.1
  let A := d.2.2.1
  let entries := d.2.2.2
  decide (0 < X) && decide (0 < Q) && decide (0 < A) &&
    decide (entries.length = X * Q * A) &&
    entries.all (fun r => ratRepCanonical r &&
      ratRepLe (false, 0, 1) r && ratRepLe r (false, 1, 1)) &&
    (List.range X).all (fun x =>
      (List.range Q).all (fun q =>
        (List.range A).any (fun a =>
          match entries[(x * Q + q) * A + a]? with
          | some r => ratRepLe r (false, 0, 1) && ratRepLe (false, 0, 1) r
          | none => false)))

/-- Decode `x : ℕ` into `Option LossTableData`, succeeding iff `x = encodeLossTable T`. -/
def decodeLossTableData (x : ℕ) : Option LossTableData :=
  let p1 := Nat.unpair x
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  match decodeRatList (decodeNatList p3.2) with
  | some rs =>
    let d : LossTableData := (p1.1, p2.1, p3.1, rs)
    if validLossTableData d then some d else none
  | none => none

/-- Entry lookup `(x, q, a)` inside `LossTableData`. -/
def tableDataCost (d : LossTableData) (x q a : ℕ) : RatRep :=
  d.2.2.2.getD ((x * d.2.1 + q) * d.2.2.1 + a) (false, 0, 1)

lemma flatten_map_finRange_length {α : Type*} (n : ℕ) (f : Fin n → List α)
    (m : ℕ) (hm : ∀ i, (f i).length = m) :
    (((List.finRange n).map f).foldr (· ++ ·) []).length = n * m := by
  have hlen : ∀ (L : List (Fin n)),
      ((L.map f).foldr (· ++ ·) []).length = L.length * m := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_append, List.length_cons,
        hm a, ih, Nat.succ_mul, Nat.add_comm]
  rw [hlen, List.length_finRange]

lemma flatten_map_finRange_getElem? {α : Type*} (n : ℕ) (f : Fin n → List α)
    (m : ℕ) (hm : ∀ i, (f i).length = m) (i : Fin n) (j : Fin m) :
    (((List.finRange n).map f).foldr (· ++ ·) [])[i.1 * m + j.1]? = (f i)[j.1]? := by
  have hgen : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length) (j : Fin m),
      ((L.map f).foldr (· ++ ·) [])[k * m + j.1]? = (f L[k])[j.1]? := by
    intro L
    induction L with
    | nil => intro k hk; cases hk
    | cons a L ih =>
      intro k hk j
      cases k with
      | zero =>
        simp only [List.map_cons, List.foldr_cons, List.getElem_cons_zero, Nat.zero_mul,
          Nat.zero_add]
        have hlt : j.1 < (f a).length := by rw [hm a]; exact j.2
        rw [List.getElem?_append_left hlt]
      | succ k' =>
        have hk' : k' < L.length := Nat.succ_lt_succ_iff.mp hk
        simp only [List.map_cons, List.foldr_cons, List.getElem_cons_succ]
        have hge : (f a).length ≤ (k' + 1) * m + j.1 := by
          rw [hm a, Nat.succ_mul]
          omega
        rw [List.getElem?_append_right hge, hm a]
        have hidx : (k' + 1) * m + j.1 - m = k' * m + j.1 := by
          rw [Nat.succ_mul]
          omega
        rw [hidx]
        exact ih k' hk' j
  have hget := hgen (List.finRange n) i.1 (by simp) j
  simpa using hget

lemma encodeLossTable_entries_get (T : LossTable) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    let entries : List ℕ :=
      ((List.finRange T.X).map fun x' =>
        ((List.finRange T.Q).map fun q' =>
          (List.finRange T.A).map fun a' =>
            encodeRat (T.c x' q' a')).foldr (· ++ ·) []).foldr (· ++ ·) []
    entries[(x.1 * T.Q + q.1) * T.A + a.1]? = some (encodeRat (T.c x q a)) := by
  intro entries
  let inner : Fin T.X → List ℕ := fun x' =>
    ((List.finRange T.Q).map fun q' =>
      (List.finRange T.A).map fun a' =>
        encodeRat (T.c x' q' a')).foldr (· ++ ·) []
  have hinner_len : ∀ x', (inner x').length = T.Q * T.A := fun x' =>
    flatten_map_finRange_length T.Q _ T.A (fun q' => by simp)
  have houter := flatten_map_finRange_getElem? T.X inner (T.Q * T.A) hinner_len x
    ⟨q.1 * T.A + a.1, by
      have : (q.1 + 1) * T.A ≤ T.Q * T.A := Nat.mul_le_mul_right T.A q.2
      rw [Nat.succ_mul] at this
      omega⟩
  have hidx : x.1 * (T.Q * T.A) + (q.1 * T.A + a.1) = (x.1 * T.Q + q.1) * T.A + a.1 := by
    ring
  rw [hidx] at houter
  have hq := flatten_map_finRange_getElem? T.Q
    (fun q' => (List.finRange T.A).map fun a' => encodeRat (T.c x q' a')) T.A
    (fun _ => by simp) q a
  dsimp [entries, inner]
  rw [houter, hq]
  simp

lemma decodeRatList_map_encodeRat (L : List ℚ) :
    decodeRatList (L.map encodeRat) = some (L.map ratToRatRep) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    simp only [List.map_cons, decodeRatList, decodeRatRep_encodeRat, ih]

lemma decodeLossTableData_encodeLossTable (T : LossTable) :
    ∃ rs, decodeLossTableData (encodeLossTable T) = some (T.X, T.Q, T.A, rs) ∧
      rs.length = T.X * T.Q * T.A ∧
      ∀ (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A),
        ratRepToRat (tableDataCost (T.X, T.Q, T.A, rs) x.1 q.1 a.1) = T.c x q a := by
  let rawEntries : List ℚ :=
    ((List.finRange T.X).map fun x =>
      ((List.finRange T.Q).map fun q =>
        (List.finRange T.A).map fun a => T.c x q a).foldr (· ++ ·) []).foldr (· ++ ·) []
  have hmap :
      ((List.finRange T.X).map fun x =>
        ((List.finRange T.Q).map fun q =>
          (List.finRange T.A).map fun a =>
            encodeRat (T.c x q a)).foldr (· ++ ·) []).foldr (· ++ ·) [] =
      rawEntries.map encodeRat := by
    dsimp [rawEntries]
    have hfold : ∀ {α β : Type} (f : α → β) (L : List (List α)),
        (L.map (List.map f)).foldr (· ++ ·) [] =
        ((L.foldr (· ++ ·) []).map f) := by
      intro α β f L
      induction L with
      | nil => rfl
      | cons a L ih => simp [List.map_append, ih]
    rw [← hfold encodeRat, List.map_map]
    congr 1
    refine congrArg (fun g => (List.finRange T.X).map g) ?_
    funext x
    simp only [Function.comp_def]
    rw [← hfold encodeRat, List.map_map]
    refine congrArg (List.foldr (· ++ ·) []) (List.map_congr_left fun q _ => ?_)
    dsimp only [Function.comp_def]
    rw [List.map_map]
    rfl
  let rs := rawEntries.map ratToRatRep
  have hrs_len : rs.length = T.X * T.Q * T.A := by
    dsimp [rs, rawEntries]
    rw [List.length_map, flatten_map_finRange_length T.X _ (T.Q * T.A)]
    · rw [Nat.mul_assoc]
    · intro x
      exact flatten_map_finRange_length T.Q _ T.A (fun _ => by simp)
  have hrs_get : ∀ (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A),
      rs[(x.1 * T.Q + q.1) * T.A + a.1]? = some (ratToRatRep (T.c x q a)) := by
    intro x q a
    have hget := encodeLossTable_entries_get T x q a
    dsimp only at hget
    rw [hmap, List.getElem?_map] at hget
    dsimp [rs]
    rw [List.getElem?_map]
    cases hraw : rawEntries[(x.1 * T.Q + q.1) * T.A + a.1]? with
    | none => simp [hraw] at hget
    | some c =>
      simp only [hraw, Option.map_some, Option.some.injEq] at hget
      have hc : c = T.c x q a := by
        have hdec := decodeRatRep_encodeRat c
        rw [hget, decodeRatRep_encodeRat] at hdec
        simp only [Option.some.injEq] at hdec
        have h1 := congrArg ratRepToRat hdec
        simpa [ratRepToRat_ratToRatRep] using h1.symm
      simp [hc]
  have hvalid : validLossTableData (T.X, T.Q, T.A, rs) = true := by
    unfold validLossTableData
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      List.mem_range]
    refine ⟨⟨⟨⟨⟨T.hX, T.hQ⟩, T.hA⟩, hrs_len⟩, ?_⟩, ?_⟩
    · intro r hr
      dsimp [rs] at hr
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      have hq_mem : ∃ x0 q0 a0, q = T.c x0 q0 a0 := by
        dsimp [rawEntries] at *
        clear hrs_len hrs_get hmap
        have hmem_fold : ∀ {α : Type} (x : α) (L : List (List α)),
            x ∈ L.foldr (· ++ ·) [] → ∃ l ∈ L, x ∈ l := by
          intro α x L h
          induction L with
          | nil => simp at h
          | cons a L ih =>
            simp only [List.foldr_cons, List.mem_append] at h
            rcases h with ha | hL
            · exact ⟨a, List.mem_cons_self, ha⟩
            · obtain ⟨l, hl, hxl⟩ := ih hL
              exact ⟨l, List.mem_cons_of_mem a hl, hxl⟩
        rename_i hq_raw
        obtain ⟨l1, hl1, hql1⟩ := hmem_fold q _ hq_raw
        obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hl1
        obtain ⟨l2, hl2, hql2⟩ := hmem_fold q _ hql1
        obtain ⟨q0, _, rfl⟩ := List.mem_map.mp hl2
        obtain ⟨a0, _, rfl⟩ := List.mem_map.mp hql2
        exact ⟨x0, q0, a0, rfl⟩
      obtain ⟨x0, q0, a0, rfl⟩ := hq_mem
      have hcan := ratToRatRep_canonical (T.c x0 q0 a0)
      have hb := T.h_bounds x0 q0 a0
      have hle0 : ratRepLe (false, 0, 1) (ratToRatRep (T.c x0 q0 a0)) = true := by
        rw [ratRepLe_iff, ratRepToRat_ratToRatRep]
        simpa [ratRepToRat] using hb.1
      have hle1 : ratRepLe (ratToRatRep (T.c x0 q0 a0)) (false, 1, 1) = true := by
        rw [ratRepLe_iff, ratRepToRat_ratToRatRep]
        simpa [ratRepToRat] using hb.2
      exact ⟨⟨hcan, hle0⟩, hle1⟩
    · intro x hx q hq
      obtain ⟨a0, ha0⟩ := T.h_row_min ⟨x, hx⟩ ⟨q, hq⟩
      refine ⟨a0.1, a0.2, ?_⟩
      rw [hrs_get ⟨x, hx⟩ ⟨q, hq⟩ a0, ha0]
      simp only [Bool.and_eq_true, ratRepLe_iff, ratRepToRat_ratToRatRep]
      simp [ratRepToRat]
  refine ⟨rs, ?_, hrs_len, fun x q a => ?_⟩
  · unfold decodeLossTableData encodeLossTable
    simp only [Nat.unpair_pair, decodeNatList_encodeNatList, hmap,
      decodeRatList_map_encodeRat]
    have hv : validLossTableData (T.X, T.Q, T.A, rawEntries.map ratToRatRep) = true := hvalid
    rw [hv]
    rfl
  · unfold tableDataCost
    have hidx : (x.1 * T.Q + q.1) * T.A + a.1 < rs.length := by
      rw [hrs_len]
      have h1 : x.1 * T.Q + q.1 < T.X * T.Q := by
        have : (x.1 + 1) * T.Q ≤ T.X * T.Q := Nat.mul_le_mul_right T.Q x.2
        rw [Nat.succ_mul] at this
        omega
      have h2 : ((x.1 * T.Q + q.1) + 1) * T.A ≤ (T.X * T.Q) * T.A :=
        Nat.mul_le_mul_right T.A h1
      rw [Nat.succ_mul] at h2
      omega
    have hget := hrs_get x q a
    have hgetD : rs.getD ((x.1 * T.Q + q.1) * T.A + a.1) (false, 0, 1) =
        ratToRatRep (T.c x q a) := by
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
    rw [hgetD, ratRepToRat_ratToRatRep]

lemma decodeLossTableData_some_imp (x : ℕ) (d : LossTableData)
    (h : decodeLossTableData x = some d) :
    ∃ T : LossTable, x = encodeLossTable T ∧
      d.1 = T.X ∧ d.2.1 = T.Q ∧ d.2.2.1 = T.A ∧
      ∀ (i : Fin T.X) (q : Fin T.Q) (a : Fin T.A),
        ratRepToRat (tableDataCost d i.1 q.1 a.1) = T.c i q a := by
  unfold decodeLossTableData at h
  dsimp only at h
  cases hrs : decodeRatList
      (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).2) with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs] at h
    split_ifs at h with hval
    · simp only [Option.some.injEq] at h
      subst h
      unfold validLossTableData at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        List.mem_range] at hval
      rcases hval with ⟨⟨⟨⟨⟨hX, hQ⟩, hA⟩, hlen⟩, hbounds⟩, hmin⟩
      set X := (Nat.unpair x).1
      set Q := (Nat.unpair (Nat.unpair x).2).1
      set A := (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).1
      have hidx_lt : ∀ (i : Fin X) (q : Fin Q) (a : Fin A),
          (i.1 * Q + q.1) * A + a.1 < rs.length := by
        intro i q a
        rw [hlen]
        have h1 : i.1 * Q + q.1 < X * Q := by
          have : (i.1 + 1) * Q ≤ X * Q := Nat.mul_le_mul_right Q i.2
          rw [Nat.succ_mul] at this
          omega
        have h2 : ((i.1 * Q + q.1) + 1) * A ≤ X * Q * A := Nat.mul_le_mul_right A h1
        rw [Nat.succ_mul] at h2
        omega
      let c : Fin X → Fin Q → Fin A → ℚ := fun i q a =>
        ratRepToRat (tableDataCost (X, Q, A, rs) i.1 q.1 a.1)
      let T : LossTable :=
        { X := X, Q := Q, A := A, hX := hX, hQ := hQ, hA := hA, c := c
          h_bounds := by
            intro i q a
            have hlt := hidx_lt i q a
            have hmem : rs[(i.1 * Q + q.1) * A + a.1] ∈ rs := List.getElem_mem hlt
            have hb := hbounds _ hmem
            have hgetD : tableDataCost (X, Q, A, rs) i.1 q.1 a.1 =
                rs[(i.1 * Q + q.1) * A + a.1] := by
              simp [tableDataCost, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            dsimp [c]
            rw [hgetD]
            refine ⟨?_, ?_⟩
            · have := (ratRepLe_iff (false, 0, 1) _).mp hb.1.2
              simpa [ratRepToRat] using this
            · have := (ratRepLe_iff _ (false, 1, 1)).mp hb.2
              simpa [ratRepToRat] using this
          h_row_min := by
            intro i q
            obtain ⟨a, ha, hamin⟩ := hmin i.1 i.2 q.1 q.2
            refine ⟨⟨a, ha⟩, ?_⟩
            have hlt := hidx_lt i q ⟨a, ha⟩
            rw [List.getElem?_eq_getElem hlt] at hamin
            simp only [Bool.and_eq_true, ratRepLe_iff] at hamin
            have hgetD : tableDataCost (X, Q, A, rs) i.1 q.1 a =
                rs[(i.1 * Q + q.1) * A + a] := by
              simp [tableDataCost, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            dsimp [c]
            rw [hgetD]
            have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
            rw [h0] at hamin
            exact le_antisymm hamin.1 hamin.2 }
      have hrs_map : decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).2 =
          ((List.finRange T.X).map fun i =>
            ((List.finRange T.Q).map fun q =>
              (List.finRange T.A).map fun a =>
                encodeRat (T.c i q a)).foldr (· ++ ·) []).foldr (· ++ ·) [] := by
        have hdec_gen : ∀ (ns : List ℕ) (rs' : List RatRep),
            decodeRatList ns = some rs' →
            (∀ r ∈ rs', ratRepCanonical r = true) →
            ns = rs'.map (fun r => encodeRat (ratRepToRat r)) := by
          intro ns
          induction ns with
          | nil =>
            intro rs' h1 _
            simp only [decodeRatList, Option.some.injEq] at h1
            subst h1
            rfl
          | cons n ns ih =>
            intro rs' h1 hcan
            simp only [decodeRatList] at h1
            cases hdn : decodeRatRep n with
            | none => simp [hdn] at h1
            | some r =>
              cases hdl : decodeRatList ns with
              | none => simp [hdn, hdl] at h1
              | some rs'' =>
                simp only [hdn, hdl, Option.some.injEq] at h1
                subst h1
                have hcan_r : ratRepCanonical r = true := hcan r List.mem_cons_self
                obtain ⟨_, q, rfl, rfl⟩ := (decodeRatRep_some_iff n r).mp hdn
                rw [List.map_cons, ratRepToRat_ratToRatRep]
                congr 1
                exact ih rs'' hdl (fun r' hr' => hcan r' (List.mem_cons_of_mem _ hr'))
        have hns_eq := hdec_gen _ rs hrs (fun r hr => (hbounds r hr).1.1)
        rw [hns_eq]
        refine List.ext_getElem ?_ ?_
        · rw [List.length_map, hlen,
            flatten_map_finRange_length T.X _ (T.Q * T.A)
              (fun _ => flatten_map_finRange_length T.Q _ T.A (fun _ => by simp))]
          dsimp [T]
          ring
        · intro idx h1 h2
          rw [List.length_map, hlen] at h1
          have hq : idx / (Q * A) < X := Nat.div_lt_of_lt_mul (by nlinarith)
          set i := idx / (Q * A)
          set rem1 := idx % (Q * A)
          have hrem1 : rem1 < Q * A := Nat.mod_lt _ (Nat.mul_pos hQ hA)
          have hq2 : rem1 / A < Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrem1)
          set q := rem1 / A
          set a := rem1 % A
          have ha2 : a < A := Nat.mod_lt _ hA
          have hidx_eq : idx = (i * Q + q) * A + a := by
            have hdiv1 := Nat.div_add_mod idx (Q * A)
            have hdiv2 := Nat.div_add_mod rem1 A
            dsimp [i, rem1, q, a] at *
            nlinarith
          have hget_rhs := encodeLossTable_entries_get T ⟨i, hq⟩ ⟨q, hq2⟩ ⟨a, ha2⟩
          have hget_lhs : (rs.map (fun r => encodeRat (ratRepToRat r)))[idx]? =
              some (encodeRat (T.c ⟨i, hq⟩ ⟨q, hq2⟩ ⟨a, ha2⟩)) := by
            rw [List.getElem?_map]
            have hlt' : idx < rs.length := by rw [hlen]; exact h1
            rw [List.getElem?_eq_getElem hlt']
            simp only [Option.map_some, Option.some.injEq]
            congr 1
            dsimp [T, c, tableDataCost]
            rw [List.getD_eq_getElem?_getD]
            have hidx_eq' : (i * Q + q) * A + a = idx := hidx_eq.symm
            rw [hidx_eq', List.getElem?_eq_getElem hlt']
            rfl
          rw [← hidx_eq] at hget_rhs
          have h_opt_eq :
              (some (rs.map (fun r => encodeRat (ratRepToRat r)))[idx]) =
              some (((List.finRange T.X).map fun x' =>
                ((List.finRange T.Q).map fun q' =>
                  (List.finRange T.A).map fun a' =>
                    encodeRat (T.c x' q' a')).foldr (· ++ ·) []).foldr (· ++ ·) [])[idx] := by
            rw [← List.getElem?_eq_getElem (by rw [List.length_map, hlen]; exact h1),
              ← List.getElem?_eq_getElem h2, hget_lhs, hget_rhs]
          exact Option.some.inj h_opt_eq
      refine ⟨T, ?_, rfl, rfl, rfl, fun _ _ _ => rfl⟩
      unfold encodeLossTable
      dsimp only
      rw [← hrs_map, encodeNatList_decodeNatList]
      dsimp [T, X, Q, A]
      rw [Nat.pair_unpair, Nat.pair_unpair, Nat.pair_unpair]

lemma decodeLossTableData_isSome_iff (x : ℕ) :
    (decodeLossTableData x).isSome ↔ ∃ T : LossTable, x = encodeLossTable T := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp x d hd
    exact ⟨T, hT⟩
  · rintro ⟨T, rfl⟩
    obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
    rw [hdec]
    rfl

lemma primrec_validLossTableData : Primrec validLossTableData := by
  have hd_X : Primrec (fun d : LossTableData => d.1) := Primrec.fst
  have hd_Q : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hd_A : Primrec (fun d : LossTableData => d.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd_E : Primrec (fun d : LossTableData => d.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h1 : Primrec (fun d : LossTableData => decide (0 < d.1)) :=
    (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hd_X
  have h2 : Primrec (fun d : LossTableData => decide (0 < d.2.1)) :=
    (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hd_Q
  have h3 : Primrec (fun d : LossTableData => decide (0 < d.2.2.1)) :=
    (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hd_A
  have h4 : Primrec (fun d : LossTableData => decide (d.2.2.2.length = d.1 * d.2.1 * d.2.2.1)) :=
    (PrimrecRel.decide Primrec.eq).comp
      (Primrec.list_length.comp hd_E)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hd_X hd_Q) hd_A)
  have h_entry : Primrec (fun r : RatRep =>
      ratRepCanonical r && ratRepLe (false, 0, 1) r && ratRepLe r (false, 1, 1)) :=
    Primrec.and.comp
      (Primrec.and.comp primrec_ratRepCanonical
        (primrec_ratRepLe.comp (Primrec.const (false, 0, 1)) Primrec.id))
      (primrec_ratRepLe.comp Primrec.id (Primrec.const (false, 1, 1)))
  have h5 : Primrec (fun d : LossTableData =>
      d.2.2.2.all (fun r => ratRepCanonical r &&
        ratRepLe (false, 0, 1) r && ratRepLe r (false, 1, 1))) :=
    Primrec.list_all hd_E (Primrec₂.mk (h_entry.comp Primrec.snd))
  have hzero_some : Primrec₂ (fun (_ : ((LossTableData × ℕ) × ℕ) × ℕ) (r : RatRep) =>
      ratRepLe r (false, 0, 1) && ratRepLe (false, 0, 1) r) :=
    Primrec₂.mk (Primrec.and.comp
      (primrec_ratRepLe.comp Primrec.snd (Primrec.const (false, 0, 1)))
      (primrec_ratRepLe.comp (Primrec.const (false, 0, 1)) Primrec.snd))
  have hzero_check : Primrec₂ (fun (p : (LossTableData × ℕ) × ℕ) (a : ℕ) =>
      match p.1.1.2.2.2[(p.1.2 * p.1.1.2.1 + p.2) * p.1.1.2.2.1 + a]? with
      | some r => ratRepLe r (false, 0, 1) && ratRepLe (false, 0, 1) r
      | none => false) := by
    have hidx : Primrec (fun q : ((LossTableData × ℕ) × ℕ) × ℕ =>
        (q.1.1.2 * q.1.1.1.2.1 + q.1.2) * q.1.1.1.2.2.1 + q.2) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp (Primrec.snd.comp
                (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
            (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))
        Primrec.snd
    have hopt : Primrec (fun q : ((LossTableData × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2.2.2[(q.1.1.2 * q.1.1.1.2.1 + q.1.2) * q.1.1.1.2.2.1 + q.2]?) :=
      Primrec.list_getElem?.comp
        (hd_E.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hidx
    have hraw : Primrec _ := Primrec.option_casesOn hopt (Primrec.const false) hzero_some
    refine Primrec₂.mk (hraw.of_eq (fun q => ?_))
    dsimp only
    cases q.1.1.1.2.2.2[(q.1.1.2 * q.1.1.1.2.1 + q.1.2) * q.1.1.1.2.2.1 + q.2]? <;> rfl
  have hq_check : Primrec₂ (fun (p : LossTableData × ℕ) (q : ℕ) =>
      (List.range p.1.2.2.1).any (fun a =>
        match p.1.2.2.2[(p.2 * p.1.2.1 + q) * p.1.2.2.1 + a]? with
        | some r => ratRepLe r (false, 0, 1) && ratRepLe (false, 0, 1) r
        | none => false)) :=
    Primrec₂.mk (Primrec.list_any
      (Primrec.list_range.comp (hd_A.comp (Primrec.fst.comp Primrec.fst))) hzero_check)
  have hx_check : Primrec₂ (fun (d : LossTableData) (x : ℕ) =>
      (List.range d.2.1).all (fun q =>
        (List.range d.2.2.1).any (fun a =>
          match d.2.2.2[(x * d.2.1 + q) * d.2.2.1 + a]? with
          | some r => ratRepLe r (false, 0, 1) && ratRepLe (false, 0, 1) r
          | none => false))) :=
    Primrec₂.mk (Primrec.list_all
      (Primrec.list_range.comp (hd_Q.comp Primrec.fst)) hq_check)
  have h6 : Primrec (fun d : LossTableData =>
      (List.range d.1).all (fun x =>
        (List.range d.2.1).all (fun q =>
          (List.range d.2.2.1).any (fun a =>
            match d.2.2.2[(x * d.2.1 + q) * d.2.2.1 + a]? with
            | some r => ratRepLe r (false, 0, 1) && ratRepLe (false, 0, 1) r
            | none => false)))) :=
    Primrec.list_all (Primrec.list_range.comp hd_X) hx_check
  have hvalid : Primrec (fun d : LossTableData =>
      decide (0 < d.1) && decide (0 < d.2.1) && decide (0 < d.2.2.1) &&
        decide (d.2.2.2.length = d.1 * d.2.1 * d.2.2.1) &&
        d.2.2.2.all (fun r => ratRepCanonical r &&
          ratRepLe (false, 0, 1) r && ratRepLe r (false, 1, 1)) &&
        (List.range d.1).all (fun x =>
          (List.range d.2.1).all (fun q =>
            (List.range d.2.2.1).any (fun a =>
              match d.2.2.2[(x * d.2.1 + q) * d.2.2.1 + a]? with
              | some r => ratRepLe r (false, 0, 1) && ratRepLe (false, 0, 1) r
              | none => false)))) :=
    Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5)
      h6
  exact hvalid.of_eq (fun d => by unfold validLossTableData; rfl)

lemma primrec_decodeLossTableData : Primrec decodeLossTableData := by
  have hp1 : Primrec (fun x : ℕ => Nat.unpair x) := Primrec.unpair
  have hp2 : Primrec (fun x : ℕ => Nat.unpair (Nat.unpair x).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp1)
  have hp3 : Primrec (fun x : ℕ => Nat.unpair (Nat.unpair (Nat.unpair x).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp2)
  have hrl : Primrec (fun x : ℕ =>
      decodeRatList (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).2)) :=
    primrec_decodeRatList.comp (primrec_decodeNatList.comp (Primrec.snd.comp hp3))
  have hd : Primrec (fun p : ℕ × List RatRep =>
      ((Nat.unpair p.1).1, (Nat.unpair (Nat.unpair p.1).2).1,
        (Nat.unpair (Nat.unpair (Nat.unpair p.1).2).2).1, p.2)) :=
    Primrec.pair (Primrec.fst.comp (hp1.comp Primrec.fst))
      (Primrec.pair (Primrec.fst.comp (hp2.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp (hp3.comp Primrec.fst)) Primrec.snd))
  have hsome : Primrec₂ (fun (x : ℕ) (rs : List RatRep) =>
      let d : LossTableData :=
        ((Nat.unpair x).1, (Nat.unpair (Nat.unpair x).2).1,
          (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).1, rs)
      if validLossTableData d = true then some d else (none : Option LossTableData)) :=
    Primrec₂.mk (Primrec.ite
      (Primrec.eq.comp (primrec_validLossTableData.comp hd) (Primrec.const true))
      (Primrec.option_some.comp hd) (Primrec.const (none : Option LossTableData)))
  have hbody : Primrec _ :=
    Primrec.option_casesOn hrl (Primrec.const (none : Option LossTableData)) hsome
  refine hbody.of_eq (fun x => ?_)
  dsimp [decodeLossTableData]
  cases decodeRatList (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).2) <;> rfl

end CodecsAndPrimrec

/-! ## Shared Coding & Finset Utilities -/

section SharedCodingUtils

/-- Primitive-recursive bounded universal quantifier on `0..n-1`. -/
def allRange (n : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range n).all p

/-- Primitive-recursive bounded existential quantifier on `0..n-1`. -/
def anyRange (n : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range n).any p

/-- Primitive-recursive bounded natural sum on `0..n-1`. -/
def sumRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range n).map f).sum

/-- Primitive-recursive bounded `RatRep` sum on `0..n-1`. -/
def ratSumRange (n : ℕ) (f : ℕ → RatRep) : RatRep :=
  ((List.range n).map f).foldr ratRepAdd (false, 0, 1)

lemma allRange_eq_true (n : ℕ) (p : ℕ → Bool) :
    allRange n p = true ↔ ∀ i < n, p i = true := by
  simp [allRange, List.all_eq_true, List.mem_range]

lemma allRange_iff (n : ℕ) (p : ℕ → Bool) :
    allRange n p = true ↔ ∀ i < n, p i = true :=
  allRange_eq_true n p

lemma anyRange_eq_true (n : ℕ) (p : ℕ → Bool) :
    anyRange n p = true ↔ ∃ i < n, p i = true := by
  simp [anyRange, List.any_eq_true, List.mem_range]

lemma sumRange_eq_fin_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ i : Fin n, f i.1 := by
  unfold sumRange
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

lemma ratRepToRat_ratSumRange (n : ℕ) (f : ℕ → RatRep) :
    ratRepToRat (ratSumRange n f) = ∑ i : Fin n, ratRepToRat (f i.1) := by
  unfold ratSumRange
  induction n with
  | zero => simp [ratRepToRat]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append,
      List.foldr_cons, List.foldr_nil]
    have hfold : ∀ (L : List RatRep) (init : RatRep),
        ratRepToRat (L.foldr ratRepAdd init) =
          ratRepToRat init + (L.map ratRepToRat).sum := by
      intro L init
      induction L with
      | nil => simp
      | cons a L ihL =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, ratRepToRat_add, ihL]
        ring
    rw [hfold, Fin.sum_univ_castSucc, ratRepToRat_add]
    have hfold0 := hfold ((List.range m).map f) (false, 0, 1)
    have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
    rw [h0, zero_add] at hfold0
    rw [ih] at hfold0
    rw [← hfold0, h0]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

lemma primrec_allRange {α : Type*} [Primcodable α] {fn : α → ℕ} {p : α → ℕ → Bool}
    (hfn : Primrec fn) (hp : Primrec₂ p) :
    Primrec (fun a => allRange (fn a) (p a)) :=
  Primrec.list_all (Primrec.list_range.comp hfn) hp

lemma primrec_anyRange {α : Type*} [Primcodable α] {fn : α → ℕ} {p : α → ℕ → Bool}
    (hfn : Primrec fn) (hp : Primrec₂ p) :
    Primrec (fun a => anyRange (fn a) (p a)) :=
  Primrec.list_any (Primrec.list_range.comp hfn) hp

lemma primrec_sumRange {α : Type*} [Primcodable α] {fn : α → ℕ} {f : α → ℕ → ℕ}
    (hfn : Primrec fn) (hf : Primrec₂ f) :
    Primrec (fun a => sumRange (fn a) (f a)) :=
  Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hfn) hf)

lemma primrec_ratSumRange {α : Type*} [Primcodable α] {fn : α → ℕ} {f : α → ℕ → RatRep}
    (hfn : Primrec fn) (hf : Primrec₂ f) :
    Primrec (fun a => ratSumRange (fn a) (f a)) :=
  Primrec.list_foldr (Primrec.list_map (Primrec.list_range.comp hfn) hf)
    (Primrec.const (false, 0, 1))
    (Primrec.to₂ (primrec_ratRepAdd.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))

/-- Base-`base` digit at position `i`. -/
def digitAt (base idx i : ℕ) : ℕ :=
  (idx / base ^ i) % base

lemma digitAt_lt {base : ℕ} (hbase : 0 < base) (idx i : ℕ) :
    digitAt base idx i < base :=
  Nat.mod_lt _ hbase

/-- Encode a tuple `Fin b → Fin base` into `0 .. base^b - 1`. -/
def tupleToNat (base b : ℕ) (u : Fin b → Fin base) : ℕ :=
  ∑ i : Fin b, (u i).1 * base ^ i.1

/-- Decode `idx < base^b` to `Fin b → Fin base`. -/
def natToTuple {base : ℕ} (hbase : 0 < base) (b idx : ℕ) : Fin b → Fin base :=
  fun i => ⟨digitAt base idx i.1, digitAt_lt hbase idx i.1⟩

lemma tupleToNat_lt {base : ℕ} (hbase : 0 < base) (b : ℕ) (u : Fin b → Fin base) :
    tupleToNat base b u < base ^ b := by
  induction b with
  | zero => simp [tupleToNat]
  | succ m ih =>
    rw [tupleToNat, Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin m => u i.castSucc)
    have hprev_eq : ∑ i : Fin m, (u i.castSucc).1 * base ^ (i.castSucc : Fin (m + 1)).1 =
        tupleToNat base m (fun i : Fin m => u i.castSucc) := rfl
    rw [hprev_eq]
    have hlast : (u (Fin.last m)).1 ≤ base - 1 := Nat.le_pred_of_lt (u (Fin.last m)).2
    have hmul : (u (Fin.last m)).1 * base ^ m ≤ (base - 1) * base ^ m :=
      Nat.mul_le_mul_right _ hlast
    have hpow : (base - 1) * base ^ m + base ^ m = base ^ (m + 1) := by
      calc
        (base - 1) * base ^ m + base ^ m = ((base - 1) + 1) * base ^ m := by ring
        _ = base * base ^ m := by rw [Nat.sub_add_cancel hbase]
        _ = base ^ (m + 1) := by rw [pow_succ']
    simp only [Fin.val_last]
    omega

lemma digitAt_tupleToNat {base : ℕ} (hbase : 0 < base) (b : ℕ) (u : Fin b → Fin base)
    (i : Fin b) : digitAt base (tupleToNat base b u) i.1 = (u i).1 := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [tupleToNat, Fin.sum_univ_castSucc]
    have hprev_eq : ∑ j : Fin m, (u j.castSucc).1 * base ^ (j.castSucc : Fin (m + 1)).1 =
        tupleToNat base m (fun j : Fin m => u j.castSucc) := rfl
    rw [hprev_eq]
    set S := tupleToNat base m (fun j : Fin m => u j.castSucc)
    have hS_lt : S < base ^ m := tupleToNat_lt hbase m _
    by_cases hi : i.1 < m
    · have hi' : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
      have hpow_dvd : base ^ i.1 ∣ base ^ m := Nat.pow_dvd_pow base hi.le
      have hmul_dvd : base ^ i.1 * base ∣ base ^ m := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow base (Nat.succ_le_of_lt hi)
      obtain ⟨q, hq⟩ := hmul_dvd
      have heq_sum : S + (u (Fin.last m)).1 * base ^ m =
          S + (u (Fin.last m)).1 * q * base * base ^ i.1 := by
        rw [hq]
        ring
      have hdiv : (S + (u (Fin.last m)).1 * base ^ m) / base ^ i.1 =
          S / base ^ i.1 + (u (Fin.last m)).1 * q * base := by
        rw [heq_sum, Nat.add_mul_div_right _ _ (pow_pos hbase i.1)]
      unfold digitAt
      simp only [Fin.val_last] at hdiv ⊢
      rw [hdiv, Nat.add_mul_mod_self_right]
      exact ih (fun j => u j.castSucc) ⟨i.1, hi⟩
    · have him : i.1 = m := by omega
      have hi_eq : i = Fin.last m := Fin.ext him
      rw [hi_eq]
      unfold digitAt
      simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (pow_pos hbase m), Nat.div_eq_of_lt hS_lt, zero_add]
      exact Nat.mod_eq_of_lt (u (Fin.last m)).2

lemma natToTuple_tupleToNat {base : ℕ} (hbase : 0 < base) (b : ℕ) (u : Fin b → Fin base) :
    natToTuple hbase b (tupleToNat base b u) = u := by
  funext i
  ext
  exact digitAt_tupleToNat hbase b u i

lemma tupleToNat_natToTuple {base : ℕ} (hbase : 0 < base) (b idx : ℕ) (hidx : idx < base ^ b) :
    tupleToNat base b (natToTuple hbase b idx) = idx := by
  induction b generalizing idx with
  | zero =>
    simp only [pow_zero] at hidx
    have : idx = 0 := by omega
    subst this
    simp [tupleToNat]
  | succ m ih =>
    rw [tupleToNat, Fin.sum_univ_castSucc]
    have hmod_lt : idx % base ^ m < base ^ m := Nat.mod_lt _ (pow_pos hbase m)
    have hprev : ∀ j : Fin m,
        digitAt base idx j.1 = digitAt base (idx % base ^ m) j.1 := by
      intro j
      unfold digitAt
      have hpow_dvd : base ^ j.1 * base ∣ base ^ m := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow base (Nat.succ_le_of_lt j.2)
      obtain ⟨q, hq⟩ := hpow_dvd
      have hsplit : idx = idx % base ^ m + (idx / base ^ m) * q * base * base ^ j.1 := by
        calc
          idx = base ^ m * (idx / base ^ m) + idx % base ^ m :=
            (Nat.div_add_mod idx (base ^ m)).symm
          _ = (base ^ j.1 * base * q) * (idx / base ^ m) + idx % base ^ m := by rw [hq]
          _ = idx % base ^ m + (idx / base ^ m) * q * base * base ^ j.1 := by ring
      conv_lhs => rw [hsplit]
      rw [Nat.add_mul_div_right _ _ (pow_pos hbase j.1), Nat.add_mul_mod_self_right]
    have hsum_eq :
        ∑ j : Fin m, (natToTuple hbase (m + 1) idx j.castSucc).1 *
          base ^ (j.castSucc : Fin (m + 1)).1 =
        tupleToNat base m (natToTuple hbase m (idx % base ^ m)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [natToTuple, Fin.val_castSucc]
      rw [hprev j]
    rw [hsum_eq, ih (idx % base ^ m) hmod_lt]
    have hq_lt : idx / base ^ m < base := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hbase m), ← pow_succ']
      exact hidx
    simp only [natToTuple, Fin.val_last, digitAt, Nat.mod_eq_of_lt hq_lt]
    rw [Nat.add_comm, mul_comm, Nat.div_add_mod]

lemma primrec_digitAt :
    Primrec (fun p : ℕ × ℕ × ℕ => digitAt p.1 p.2.1 p.2.2) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (primrec_nat_pow.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    Primrec.fst


lemma primrec_tableDataCost :
    Primrec (fun p : LossTableData × ℕ × ℕ × ℕ =>
      tableDataCost p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold tableDataCost
  have hL : Primrec (fun p : LossTableData × ℕ × ℕ × ℕ => p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hQ : Primrec (fun p : LossTableData × ℕ × ℕ × ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hA : Primrec (fun p : LossTableData × ℕ × ℕ × ℕ => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hx : Primrec (fun p : LossTableData × ℕ × ℕ × ℕ => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun p : LossTableData × ℕ × ℕ × ℕ => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec (fun p : LossTableData × ℕ × ℕ × ℕ => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hidx : Primrec (fun p : LossTableData × ℕ × ℕ × ℕ =>
      (p.2.1 * p.1.2.1 + p.2.2.1) * p.1.2.2.1 + p.2.2.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hx hQ) hq) hA) ha
  exact (Primrec.list_getD (false, 0, 1)).comp hL hidx


lemma ratToRatRep_ratRepToRat_of_canonical (r : RatRep) (hr : ratRepCanonical r = true) :
    ratToRatRep (ratRepToRat r) = r := by
  rcases r with ⟨s, n, d⟩
  unfold ratRepCanonical at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨⟨hd_pos, hcop⟩, h0⟩
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h0
    rcases h0 with ⟨hs, hd1⟩
    subst hs hd1
    simp [ratRepToRat, ratToRatRep]
  · have hq_eq : ratRepToRat (s, n, d) =
        if s then -((n : ℚ) / (d : ℚ)) else (n : ℚ) / (d : ℚ) := by
      simp [ratRepToRat, hd_pos.ne']
    let q := ratRepToRat (s, n, d)
    have hq_sign : decide (q.num < 0) = s := by
      cases s
      · have hpos : 0 < q := by
          dsimp [q]; rw [hq_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (Nat.cast_pos.mpr hd_pos)
        have hnum_pos : 0 < q.num := Rat.num_pos.mpr hpos
        simp [not_lt_of_gt hnum_pos]
      · have hneg : q < 0 := by
          dsimp [q]; rw [hq_eq]; simp only [↓reduceIte, neg_lt_zero]
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (Nat.cast_pos.mpr hd_pos)
        have hnum_neg : q.num < 0 := Rat.num_neg.mpr hneg
        simp [hnum_neg]
    have habs_eq : (q.num.natAbs : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := by
      have hqd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      cases s
      · have hpos : 0 < q := by
          dsimp [q]; rw [hq_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (Nat.cast_pos.mpr hd_pos)
        have hnum_nn : 0 ≤ q.num := (Rat.num_pos.mpr hpos).le
        have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
        have h1 : (q.num.natAbs : ℚ) = (q.num : ℚ) := by rw [← Int.cast_natCast, hnat]
        rw [h1, hqd]
        dsimp [q]; rw [hq_eq]; simp
      · have hneg : q < 0 := by
          dsimp [q]; rw [hq_eq]; simp only [↓reduceIte, neg_lt_zero]
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (Nat.cast_pos.mpr hd_pos)
        have hnum_neg : q.num < 0 := Rat.num_neg.mpr hneg
        have hneg_nn : 0 ≤ -q.num := by omega
        have hnat : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
          have : (q.num.natAbs : ℤ) = -q.num := by
            rw [← Int.natAbs_neg, Int.natAbs_of_nonneg hneg_nn]
          rw [← Int.cast_natCast, this, Int.cast_neg]
        rw [hnat, neg_div, hqd]
        dsimp [q]; rw [hq_eq]; simp
    have hmul : q.num.natAbs * d = n * q.den := by
      have h1 : (q.num.natAbs : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
        have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hqdQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
        rw [div_eq_div_iff hqdQ hdQ] at habs_eq
        exact habs_eq
      exact_mod_cast h1
    have hcop1 : Nat.Coprime n d := hcop
    have hcop2 : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hdvd1 : d ∣ q.den := hcop1.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
    have hdvd2 : q.den ∣ d := hcop2.symm.dvd_of_dvd_mul_left ⟨n, by linarith⟩
    have hden_eq : q.den = d := Nat.dvd_antisymm hdvd2 hdvd1
    have hnum_eq : q.num.natAbs = n := by
      rw [hden_eq] at hmul
      exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
    unfold ratToRatRep
    rw [hq_sign, hnum_eq, hden_eq]


/-- Primitive-recursive bounded `RatRep` minimum over `0..n-1`. -/
def ratMinRange (n : ℕ) (f : ℕ → RatRep) (init : RatRep) : RatRep :=
  ((List.range n).map f).foldr (fun r acc => if ratRepLe r acc then r else acc) init


lemma ratRepToRat_ratMinRange (n : ℕ) (f : ℕ → RatRep) (init : RatRep) :
    ratRepToRat (ratMinRange n f init) =
      Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Option (Fin n))).Nonempty)
        (fun o => Option.casesOn o (ratRepToRat init) (fun i => ratRepToRat (f i.1))) := by
  unfold ratMinRange
  induction n generalizing init with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldr_nil]
    symm
    let g : Option (Fin 0) → ℚ :=
      fun o => Option.casesOn o (ratRepToRat init) (fun i => ratRepToRat (f i.1))
    change Finset.univ.inf'
        (Finset.univ_nonempty : (Finset.univ : Finset (Option (Fin 0))).Nonempty)
        g = ratRepToRat init
    refine le_antisymm (Finset.inf'_le g (Finset.mem_univ (none : Option (Fin 0)))) ?_
    refine Finset.le_inf' _ _ (fun o _ => ?_)
    rcases o with _ | i
    · exact le_rfl
    · exact Fin.elim0 i
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append,
      List.foldr_cons, List.foldr_nil]
    set cur := if ratRepLe (f m) init then f m else init
    have hcur : ratRepToRat cur = min (ratRepToRat (f m)) (ratRepToRat init) := by
      dsimp [cur]
      by_cases hle : ratRepLe (f m) init = true
      · simp only [hle, ↓reduceIte]
        rw [ratRepLe_iff] at hle
        exact (min_eq_left hle).symm
      · have hgt : ratRepToRat init < ratRepToRat (f m) := by
          by_contra hno
          push Not at hno
          exact hle ((ratRepLe_iff (f m) init).mpr hno)
        simp only [hle, Bool.false_eq_true, ↓reduceIte]
        exact (min_eq_right hgt.le).symm
    have hih := ih cur
    rw [hih, hcur]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ (fun o _ => ?_)
      rcases o with _ | i
      · refine Finset.inf'_le_of_le _ (Finset.mem_univ none) ?_
        exact min_le_right _ _
      · by_cases him : i.1 < m
        · exact Finset.inf'_le _ (Finset.mem_univ (some ⟨i.1, him⟩ : Option (Fin m)))
        · have him_eq : i.1 = m := by omega
          refine Finset.inf'_le_of_le _ (Finset.mem_univ none) ?_
          simp only [him_eq]
          exact min_le_left _ _
    · refine Finset.le_inf' _ _ (fun o _ => ?_)
      rcases o with _ | i
      · exact le_min
          (Finset.inf'_le _ (Finset.mem_univ (some (Fin.last m))))
          (Finset.inf'_le _ (Finset.mem_univ none))
      · exact Finset.inf'_le _ (Finset.mem_univ (some i.castSucc))


lemma ratRepToRat_ratMinRange_pos {n : ℕ} (hn : 0 < n) (f : ℕ → RatRep) (init : RatRep)
    (hinit : ∀ i : Fin n, ratRepToRat (f i.1) ≤ ratRepToRat init) :
    ratRepToRat (ratMinRange n f init) =
      Finset.univ.inf' (fin_univ_nonempty hn) (fun i : Fin n => ratRepToRat (f i.1)) := by
  rw [ratRepToRat_ratMinRange]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ (fun i _ => ?_)
    exact Finset.inf'_le _ (Finset.mem_univ (some i))
  · refine Finset.le_inf' _ _ (fun o _ => ?_)
    rcases o with _ | i
    · have h0 := hinit ⟨0, hn⟩
      exact le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩)) h0
    · exact Finset.inf'_le _ (Finset.mem_univ i)


private lemma ratMinRange_def_eq (n : ℕ) (f : ℕ → RatRep) (init : RatRep) :
    ratMinRange n f init =
      ((List.range n).map f).foldr (fun r acc => if ratRepLe r acc then r else acc) init :=
  rfl


lemma primrec_ratMinRange {α : Type*} [Primcodable α] {fn : α → ℕ} {f : α → ℕ → RatRep}
    {init : α → RatRep} (hfn : Primrec fn) (hf : Primrec₂ f) (hinit : Primrec init) :
    Primrec (fun a => ratMinRange (fn a) (f a) (init a)) := by
  let step : α → RatRep × RatRep → RatRep := fun _ p =>
    if ratRepLe p.1 p.2 then p.1 else p.2
  have hstep : Primrec₂ step :=
    Primrec₂.mk (Primrec.ite (Primrec.eq.comp (primrec_ratRepLe.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr (Primrec.list_map (Primrec.list_range.comp hfn) hf) hinit hstep).of_eq
    (fun _ => rfl)


/-- Equivalence between `Word base b` and `Fin (base ^ b)` when `0 < base`. -/
def wordEquivFin (base b : ℕ) (hbase : 0 < base) : Word base b ≃ Fin (base ^ b) where
  toFun := fun u => ⟨tupleToNat base b u, tupleToNat_lt hbase b u⟩
  invFun := fun idx => natToTuple hbase b idx.1
  left_inv := fun u => natToTuple_tupleToNat hbase b u
  right_inv := fun idx => Fin.ext (tupleToNat_natToTuple hbase b idx.1 idx.2)


lemma sumRange_eq_sum_fin (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    unfold sumRange at ih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    simp


lemma ratRepCanonical_nonneg_fields {r : RatRep} (hcan : ratRepCanonical r = true)
    (hnn : 0 ≤ ratRepToRat r) : r.1 = false ∧ 0 < r.2.2 := by
  unfold ratRepCanonical at hcan
  unfold ratRepToRat at hnn
  by_cases hr0 : r.2.1 = 0
  · simp only [hr0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hcan
    exact ⟨hcan.2.1, hcan.1.1⟩
  · simp only [hr0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcan
    have hden_pos : 0 < r.2.2 := hcan.1.1
    refine ⟨?_, hden_pos⟩
    by_contra h1
    have htrue : r.1 = true := by cases h : r.1 <;> simp_all
    simp only [hden_pos.ne', ↓reduceIte, htrue] at hnn
    have hnum_pos : (0 : ℚ) < (r.2.1 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hdenR_pos : (0 : ℚ) < (r.2.2 : ℚ) := Nat.cast_pos.mpr hden_pos
    have hdiv_pos : (0 : ℚ) < (r.2.1 : ℚ) / (r.2.2 : ℚ) := div_pos hnum_pos hdenR_pos
    linarith


lemma pow_sub_pow_eq_sum (x y : ℝ) (n : ℕ) :
    y ^ n - x ^ n = (y - x) * ∑ t ∈ Finset.range n, y ^ t * x ^ (n - 1 - t) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ, pow_succ]
    have hsplit : y ^ m * y - x ^ m * x = y ^ m * (y - x) + x * (y ^ m - x ^ m) := by ring
    rw [hsplit, ih, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ t ∈ Finset.range m, y ^ t * x ^ (m - t) =
        x * ∑ t ∈ Finset.range m, y ^ t * x ^ (m - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htm : t < m := Finset.mem_range.mp ht
      have hpow : x ^ (m - t) = x * x ^ (m - 1 - t) := by
        have hsub : m - t = (m - 1 - t) + 1 := by omega
        rw [hsub, pow_succ']
      rw [hpow]
      ring
    rw [hsum]
    ring


lemma K_J_le_of_cost_shift (T₁ T₂ : LossTable) (hX : T₁.X = T₂.X)
    (hQ : T₁.Q = T₂.Q) (hA : T₁.A = T₂.A) {D₁ D₂ : ℚ} (hD1 : 0 ≤ D₁) (hD2 : 0 ≤ D₂)
    (hshift : ∀ (x : Fin T₁.X) (q : Fin T₁.Q) (a : Fin T₁.A),
      (T₂.c (Fin.cast hX x) (Fin.cast hQ q) (Fin.cast hA a) : ℝ) ≤
        (T₁.c x q a : ℝ) + ((D₂ : ℝ) - (D₁ : ℝ)))
    (b : ℕ+) :
    K_J T₂ b D₂ hD2 ≤ K_J T₁ b D₁ hD1 := by
  classical
  obtain ⟨hKle, hK1, cov, hcov, hfeas⟩ := K_J_spec T₁ b D₁ hD1
  let K := K_J T₁ b D₁ hD1
  let eX : Word T₁.X b.1 ≃ Word T₂.X b.1 :=
    { toFun := fun u i => Fin.cast hX (u i)
      invFun := fun v i => Fin.cast hX.symm (v i)
      left_inv := fun u => funext (fun i => by ext; rfl)
      right_inv := fun v => funext (fun i => by ext; rfl) }
  let eQ : (Fin b.1 → Fin T₁.Q) ≃ (Fin b.1 → Fin T₂.Q) :=
    { toFun := fun q i => Fin.cast hQ (q i)
      invFun := fun q i => Fin.cast hQ.symm (q i)
      left_inv := fun q => funext (fun i => by ext; rfl)
      right_inv := fun q => funext (fun i => by ext; rfl) }
  let cov₂ : Fin K → Finset (Word T₂.X b.1) := fun k => (cov k).image eX
  have hcov₂ : ∀ u₂ : Word T₂.X b.1, ∃ k : Fin K, u₂ ∈ cov₂ k := by
    intro u₂
    obtain ⟨k, hk⟩ := hcov (eX.symm u₂)
    refine ⟨k, Finset.mem_image.mpr ⟨eX.symm u₂, hk, eX.apply_symm_apply u₂⟩⟩
  have hfeas₂ : ∀ k : Fin K, ∃ dec : JDecoder T₂ b.1, IsJFeasible T₂ b D₂ (cov₂ k) dec := by
    intro k
    obtain ⟨dec₁, hdec₁⟩ := hfeas k
    let dec₂ : JDecoder T₂ b.1 := fun q₂ i =>
      { probs := fun a₂ => (dec₁ (eQ.symm q₂) i).probs (Fin.cast hA.symm a₂)
        nonneg := fun a₂ => (dec₁ (eQ.symm q₂) i).nonneg _
        sum_one := by
          have heq : (∑ a₂ : Fin T₂.A, (dec₁ (eQ.symm q₂) i).probs (Fin.cast hA.symm a₂)) =
              ∑ a₁ : Fin T₁.A, (dec₁ (eQ.symm q₂) i).probs a₁ := by
            let eA : Fin T₁.A ≃ Fin T₂.A :=
              { toFun := Fin.cast hA
                invFun := Fin.cast hA.symm
                left_inv := fun _ => by ext; rfl
                right_inv := fun _ => by ext; rfl }
            exact (Fintype.sum_equiv eA (fun a₁ => (dec₁ (eQ.symm q₂) i).probs a₁)
              (fun a₂ => (dec₁ (eQ.symm q₂) i).probs (Fin.cast hA.symm a₂))
              (fun _ => rfl)).symm
          rw [heq]
          exact (dec₁ (eQ.symm q₂) i).sum_one }
    refine ⟨dec₂, fun u₂ hu₂ q₂ => ?_⟩
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
    have h1 := hdec₁ u₁ hu₁ (eQ.symm q₂)
    let eA : Fin T₁.A ≃ Fin T₂.A :=
      { toFun := Fin.cast hA
        invFun := Fin.cast hA.symm
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
    have hsum_le : ∑ i : Fin b.1, ∑ a₂ : Fin T₂.A,
        (dec₂ q₂ i).probs a₂ * (T₂.c ((eX u₁) i) (q₂ i) a₂ : ℝ) ≤
        ∑ i : Fin b.1, ∑ a₁ : Fin T₁.A,
          (dec₁ (eQ.symm q₂) i).probs a₁ *
            ((T₁.c (u₁ i) (eQ.symm q₂ i) a₁ : ℝ) + ((D₂ : ℝ) - (D₁ : ℝ))) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← Fintype.sum_equiv eA (fun a₁ => (dec₁ (eQ.symm q₂) i).probs a₁ *
          (T₂.c ((eX u₁) i) (q₂ i) (eA a₁) : ℝ))
        (fun a₂ => (dec₂ q₂ i).probs a₂ * (T₂.c ((eX u₁) i) (q₂ i) a₂ : ℝ))
        (fun _ => rfl)]
      refine Finset.sum_le_sum (fun a₁ _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ ((dec₁ (eQ.symm q₂) i).nonneg a₁)
      have hs := hshift (u₁ i) (eQ.symm q₂ i) a₁
      have hq_eq : Fin.cast hQ (eQ.symm q₂ i) = q₂ i := by ext; rfl
      rw [hq_eq] at hs
      exact hs
    have hsum_split :
        (∑ i : Fin b.1, ∑ a₁ : Fin T₁.A, (dec₁ (eQ.symm q₂) i).probs a₁ *
          ((T₁.c (u₁ i) (eQ.symm q₂ i) a₁ : ℝ) + ((D₂ : ℝ) - (D₁ : ℝ)))) =
        (∑ i : Fin b.1, ∑ a₁ : Fin T₁.A, (dec₁ (eQ.symm q₂) i).probs a₁ *
          (T₁.c (u₁ i) (eQ.symm q₂ i) a₁ : ℝ)) + (b.1 : ℝ) * ((D₂ : ℝ) - (D₁ : ℝ)) := by
      have hinner : ∀ i : Fin b.1,
          (∑ a₁ : Fin T₁.A, (dec₁ (eQ.symm q₂) i).probs a₁ *
            ((T₁.c (u₁ i) (eQ.symm q₂ i) a₁ : ℝ) + ((D₂ : ℝ) - (D₁ : ℝ)))) =
          (∑ a₁ : Fin T₁.A, (dec₁ (eQ.symm q₂) i).probs a₁ *
            (T₁.c (u₁ i) (eQ.symm q₂ i) a₁ : ℝ)) + ((D₂ : ℝ) - (D₁ : ℝ)) := by
        intro i
        have heq : ∀ a₁ : Fin T₁.A, (dec₁ (eQ.symm q₂) i).probs a₁ *
            ((T₁.c (u₁ i) (eQ.symm q₂ i) a₁ : ℝ) + ((D₂ : ℝ) - (D₁ : ℝ))) =
            (dec₁ (eQ.symm q₂) i).probs a₁ * (T₁.c (u₁ i) (eQ.symm q₂ i) a₁ : ℝ) +
            (dec₁ (eQ.symm q₂) i).probs a₁ * ((D₂ : ℝ) - (D₁ : ℝ)) := fun _ => by ring
        rw [Finset.sum_congr rfl (fun a₁ _ => heq a₁), Finset.sum_add_distrib, ← Finset.sum_mul,
          (dec₁ (eQ.symm q₂) i).sum_one, one_mul]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    linarith
  have hcov_spec : K ≤ T₂.X ^ b.1 ∨ K_J T₂ b D₂ hD2 ≤ K := by
    rw [← hX]
    exact Or.inl hKle
  have hJcov : HasJCoverSize T₂ b D₂ K := ⟨hK1, cov₂, hcov₂, hfeas₂⟩
  rcases hcov_spec with hle | hdone
  · exact Nat.find_min' (exists_exact_J_cover T₂ b D₂ hD2) ⟨hX ▸ hle, hJcov⟩
  · exact hdone


end SharedCodingUtils

end UMT2
