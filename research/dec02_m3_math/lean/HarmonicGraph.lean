import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! A harmonic bound for a finite graph of occupied shear-bin pairs.
The row and column labels are the integers in the half-open range [0,B). -/
namespace M3Harmonic

open Finset

def hit (e : ℕ → ℕ → Bool) (i j : ℕ) : ℕ := if e i j then 1 else 0

def column (B : ℕ) (e : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  ∑ i ∈ range B, hit e i j

def edges (B : ℕ) (e : ℕ → ℕ → Bool) : ℕ :=
  ∑ j ∈ range B, column B e j

def common (B : ℕ) (e : ℕ → ℕ → Bool) (i k : ℕ) : Finset ℕ :=
  (range B).filter fun j => e i j = true ∧ e k j = true

private theorem common_sum (B : ℕ) (e : ℕ → ℕ → Bool) (i k : ℕ) :
    (common B e i k).card = ∑ j ∈ range B, hit e i j * hit e k j := by
  rw [common, Finset.card_filter]
  apply sum_congr rfl
  intro j _
  cases hi : e i j <;> cases hk : e k j <;> simp [hit, hi, hk]

private theorem wedge_identity (B : ℕ) (e : ℕ → ℕ → Bool) :
    (∑ i ∈ range B, ∑ k ∈ range B, (common B e i k).card) =
      ∑ j ∈ range B, (column B e j)^2 := by
  simp_rw [common_sum]
  calc
    _ = ∑ i ∈ range B, ∑ j ∈ range B, ∑ k ∈ range B, hit e i j * hit e k j := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ j ∈ range B, ∑ i ∈ range B, ∑ k ∈ range B, hit e i j * hit e k j :=
      sum_comm
    _ = _ := by simp only [column, pow_two, sum_mul, mul_sum]

private theorem diagonal (B : ℕ) (e : ℕ → ℕ → Bool) :
    (∑ i ∈ range B, (common B e i i).card) = edges B e := by
  simp_rw [common_sum]
  unfold edges column
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  cases h : e i j <;> simp [hit, h]

/-- If two ordered distinct rows have common columns, their minimum common
column pins all others into an interval of length at most A/(k-i). -/
theorem common_upper {B A : ℕ} {e : ℕ → ℕ → Bool}
    (rect : ∀ i < B, ∀ k < B, ∀ j < B, ∀ l < B,
      e i j = true → e k j = true → e i l = true → e k l = true →
      Nat.dist i k * Nat.dist j l ≤ A)
    {i k : ℕ} (hi : i < B) (hk : k < B) (hik : i < k) :
    (common B e i k).card ≤ 1 + A / (k-i) := by
  classical
  let S := common B e i k
  change S.card ≤ _
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : m ∈ S := min'_mem S hS
    have get {j : ℕ} (hj : j ∈ S) : j < B ∧ e i j = true ∧ e k j = true := by
      simpa [S, common] using hj
    obtain ⟨hmB, him, hkm⟩ := get hm
    have incl : S ⊆ Icc m (m + A / (k-i)) := by
      intro l hl
      obtain ⟨hlB, hil, hkl⟩ := get hl
      have hml : m ≤ l := min'_le S l hl
      have hprod := rect i hi k hk m hmB l hlB him hkm hil hkl
      rw [Nat.dist_eq_sub_of_le hik.le, Nat.dist_eq_sub_of_le hml] at hprod
      have hdiv : l-m ≤ A/(k-i) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < k-i)).mpr (by simpa [Nat.mul_comm] using hprod)
      exact mem_Icc.mpr ⟨hml, by omega⟩
    have h := card_le_card incl
    rw [Nat.card_Icc] at h
    omega
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hz]

private theorem row_upper {B A W : ℕ} {e : ℕ → ℕ → Bool}
    (rect : ∀ i < B, ∀ k < B, ∀ j < B, ∀ l < B,
      e i j = true → e k j = true → e i l = true → e k l = true →
      Nat.dist i k * Nat.dist j l ≤ A)
    {i : ℕ} (hi : i < B) :
    (∑ k ∈ range B, if i < k ∧ k-i ≤ 2*W then (common B e i k).card else 0) ≤
      ∑ h ∈ range (2*W), (1 + A / (h+1)) := by
  classical
  let S := (range B).filter fun k => i < k ∧ k-i ≤ 2*W
  have get {k : ℕ} (hk : k ∈ S) : k < B ∧ i < k ∧ k-i ≤ 2*W := by
    simpa [S] using hk
  rw [← sum_filter]
  change (∑ k ∈ S, _) ≤ _
  apply sum_le_sum_of_injOn (fun k : ℕ => k-i-1)
  · intro k hk l hl heq
    have hk' := get hk
    have hl' := get hl
    dsimp at heq
    omega
  · intro h hh
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hh
    have hk' := get hk
    apply mem_range.mpr
    omega
  · intro k hk
    obtain ⟨hkB, hik, _⟩ := get hk
    have ht : k-i-1+1 = k-i := by omega
    dsimp
    rw [ht]
    exact common_upper rect hi hkB hik
  · intros
    omega

/-- Count ordered row wedges. A common column forces the two rows within
2W, so only the short harmonic sum is paid. The A/(h+1) is natural division. -/
theorem localized_edge_bound (B A W : ℕ) (e : ℕ → ℕ → Bool)
    (band : ∀ i < B, ∀ j < B, e i j = true → Nat.dist i j ≤ W)
    (rect : ∀ i < B, ∀ k < B, ∀ j < B, ∀ l < B,
      e i j = true → e k j = true → e i l = true → e k l = true →
      Nat.dist i k * Nat.dist j l ≤ A) :
    (edges B e)^2 ≤ B * (edges B e + 2*B*(∑ h ∈ range (2*W), (1 + A/(h+1)))) := by
  classical
  let f (i k : ℕ) :=
    if i < k ∧ k-i ≤ 2*W then (common B e i k).card else 0
  let H := ∑ h ∈ range (2*W), (1 + A/(h+1))
  have sym (i k : ℕ) : common B e i k = common B e k i := by
    ext j
    simp [common, and_left_comm, and_comm]
  have reach {i k : ℕ} (hi : i < B) (hk : k < B)
      (h : (common B e i k).Nonempty) : Nat.dist i k ≤ 2*W := by
    obtain ⟨j,hj⟩ := h
    have info : j < B ∧ e i j = true ∧ e k j = true := by simpa [common] using hj
    have h1 := band i hi j info.1 info.2.1
    have h2 := band k hk j info.1 info.2.2
    unfold Nat.dist at *
    omega
  have splitW {i k : ℕ} (hi : i < B) (hk : k < B) :
      (common B e i k).card =
        (if k=i then (common B e i i).card else 0) + f i k + f k i := by
    rcases lt_trichotomy i k with hik | heq | hki
    · by_cases hgap : k-i ≤ 2*W
      · simp [f, hik, not_lt_of_ge hik.le, hik.ne', hgap]
      · have hn : ¬ (common B e i k).Nonempty := by
          intro hh
          have cap := reach hi hk hh
          rw [Nat.dist_eq_sub_of_le hik.le] at cap
          exact hgap cap
        simp [f, hik, not_lt_of_ge hik.le, hik.ne', hgap, not_nonempty_iff_eq_empty.mp hn]
    · subst k
      simp [f]
    · by_cases hgap : i-k ≤ 2*W
      · simp [f, hki, not_lt_of_ge hki.le, hki.ne, hgap, sym k i]
      · have hn : ¬ (common B e i k).Nonempty := by
          intro hh
          have cap := reach hi hk hh
          rw [Nat.dist_eq_sub_of_le_right hki.le] at cap
          exact hgap cap
        simp [f, hki, not_lt_of_ge hki.le, hki.ne, hgap, not_nonempty_iff_eq_empty.mp hn]
  have hw : (∑ i ∈ range B, ∑ k ∈ range B, (common B e i k).card) =
      edges B e + (∑ i ∈ range B, ∑ k ∈ range B, f i k) +
        (∑ i ∈ range B, ∑ k ∈ range B, f k i) := by
    calc
      _ = ∑ i ∈ range B, ∑ k ∈ range B,
            ((if k=i then (common B e i i).card else 0) + f i k + f k i) := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro k hk
        exact splitW (mem_range.mp hi) (mem_range.mp hk)
      _ = _ := by
        simp only [sum_add_distrib]
        have hdiag : (∑ i ∈ range B, ∑ k ∈ range B,
            if k=i then (common B e i i).card else 0) = edges B e := by
          rw [← diagonal]
          apply sum_congr rfl
          intro i hi
          simp [hi]
        rw [hdiag]
  have upper : (∑ i ∈ range B, ∑ k ∈ range B, f i k) ≤ B * H := by
    calc
      _ ≤ ∑ _i ∈ range B, H :=
        sum_le_sum fun _i hi => row_upper rect (mem_range.mp hi)
      _ = _ := by simp
  have rev : (∑ i ∈ range B, ∑ k ∈ range B, f k i) =
      ∑ i ∈ range B, ∑ k ∈ range B, f i k := sum_comm
  have cs : (edges B e)^2 ≤ B * (∑ j ∈ range B, (column B e j)^2) := by
    simpa [edges] using (sq_sum_le_card_mul_sum_sq (s := range B) (f := column B e))
  rw [← wedge_identity, hw, rev]
    at cs
  apply cs.trans
  apply Nat.mul_le_mul_left
  change _ ≤ edges B e + 2*B*H
  have eqn : 2*B*H = B*H + B*H := by ring
  omega

#print axioms common_upper
#print axioms localized_edge_bound
end M3Harmonic
