import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Real.Sqrt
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
    _ = _ := by
      simp only [column, pow_two, sum_mul, mul_sum]
      apply sum_congr rfl
      intro j _
      exact sum_comm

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
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm] at h
    exact h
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
    rw [ht]
    exact common_upper rect hi hkB hik
  · intros
    exact Nat.zero_le _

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
    simp [common, and_comm]
  have reach {i k : ℕ} (hi : i < B) (hk : k < B)
      (h : (common B e i k).Nonempty) : Nat.dist i k ≤ 2*W := by
    obtain ⟨j,hj⟩ := h
    have info : j < B ∧ e i j = true ∧ e k j = true := by simpa [common] using hj
    have h1 := band i hi j info.1 info.2.1
    have h2 := band k hk j info.1 info.2.2
    unfold Nat.dist at *
    omega
  have ordered {i k : ℕ} (hi : i < B) (hk : k < B) (hik : i < k) :
      f i k + f k i = (common B e i k).card := by
    have hback : ¬ (k < i ∧ i-k ≤ 2*W) := by omega
    rw [show f k i = 0 from ite_eq_right hback, Nat.add_zero]
    by_cases hg : i < k ∧ k-i ≤ 2*W
    · exact ite_eq_left hg
    · rw [show f i k = 0 from ite_eq_right hg]
      have hn : ¬ (common B e i k).Nonempty := by
        intro hh
        have h := reach hi hk hh
        rw [Nat.dist_eq_sub_of_le hik.le] at h
        exact hg ⟨hik,h⟩
      rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
  have splitW {i k : ℕ} (hi : i < B) (hk : k < B) :
      (common B e i k).card =
        (if k=i then (common B e i i).card else 0) + f i k + f k i := by
    rcases lt_trichotomy i k with hik | heq | hki
    · rw [ite_eq_right hik.ne', Nat.zero_add, ordered hi hk hik]
    · subst k
      simp [f]
    · rw [ite_eq_right hki.ne, Nat.zero_add, Nat.add_comm, ordered hk hi hki, sym k i]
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

/-- The logarithmic bound for the integer harmonic sum uses dyadic intervals. -/
theorem harmonic_dyadic (A k : ℕ) :
    (∑ h ∈ range (2^k-1), A/(h+1)) ≤ k*A := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    have hw : 2^(k+1)-1 = (2^k-1) + 2^k := by rw [pow_succ]; omega
    rw [hw, sum_range_add]
    have block : (∑ j ∈ range (2^k), A/(2^k-1+j+1)) ≤ A := by
      calc
        _ ≤ ∑ _j ∈ range (2^k), A/(2^k) :=
          sum_le_sum fun _j _ => Nat.div_le_div_left (by omega) hp
        _ = 2^k*(A/(2^k)) := by simp
        _ ≤ A := Nat.mul_div_le A (2^k)
    rw [Nat.succ_mul]
    exact add_le_add ih block

/-- A bounded degree from the band condition, without using any curvature. -/
theorem band_edge_count {B W : ℕ} {e : ℕ → ℕ → Bool}
    (band : ∀ i < B, ∀ j < B, e i j = true → Nat.dist i j ≤ W) :
    edges B e ≤ B*(2*W+1) := by
  rw [← diagonal]
  calc
    _ ≤ ∑ _i ∈ range B, (2*W+1) := by
      apply sum_le_sum
      intro i hi
      have hs : common B e i i ⊆ Icc (i-W) (i+W) := by
        intro j hj
        have info : j < B ∧ e i j = true := by simpa [common] using hj
        have cap := band i (mem_range.mp hi) j info.1 info.2
        unfold Nat.dist at cap
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hh := card_le_card hs
      rw [Nat.card_Icc] at hh
      omega
    _ = _ := by simp

noncomputable def capacity (B A W : ℕ) : ℝ :=
  Real.sqrt ((B * (B*(2*W+1) + 2*B*(∑ h ∈ range (2*W), (1+A/(h+1)))) : ℕ) : ℝ)

/-- Real bound for the exact edge count with the diagonal term eliminated. -/
theorem edges_le_capacity (B A W : ℕ) (e : ℕ → ℕ → Bool)
    (band : ∀ i < B, ∀ j < B, e i j = true → Nat.dist i j ≤ W)
    (rect : ∀ i < B, ∀ k < B, ∀ j < B, ∀ l < B,
      e i j = true → e k j = true → e i l = true → e k l = true →
      Nat.dist i k * Nat.dist j l ≤ A) :
    (edges B e : ℝ) ≤ capacity B A W := by
  let Z := 2*B*(∑ h ∈ range (2*W), (1+A/(h+1)))
  have h : (edges B e)^2 ≤ B*(B*(2*W+1)+Z) :=
    (localized_edge_bound B A W e band rect).trans
      (Nat.mul_le_mul_left B (Nat.add_le_add_right (band_edge_count band) Z))
  change (edges B e : ℝ) ≤ Real.sqrt ((B*(B*(2*W+1)+Z) : ℕ) : ℝ)
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast h

#print axioms harmonic_dyadic
#print axioms band_edge_count
#print axioms edges_le_capacity

/-- The sum in the real capacity costs one factor A per dyadic scale. -/
theorem capacity_le_dyadic (B A W k : ℕ) (hw : 2*W < 2^k) :
    capacity B A W ≤ Real.sqrt ((B*(B*(2*W+1)+2*B*(2*W+k*A)) : ℕ) : ℝ) := by
  have incl : range (2*W) ⊆ range (2^k-1) :=
    range_mono (by omega)
  have hh : (∑ h ∈ range (2*W), A/(h+1)) ≤ k*A :=
    (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)).trans
      (harmonic_dyadic A k)
  have hg : (∑ h ∈ range (2*W), (1 + A/(h+1))) ≤ 2*W+k*A := by
    simpa [sum_add_distrib] using Nat.add_le_add_left hh (2*W)
  unfold capacity
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.mul_le_mul_left B
    (Nat.add_le_add_left (Nat.mul_le_mul_left (2*B) hg) (B*(2*W+1)))

#print axioms capacity_le_dyadic
end M3Harmonic
