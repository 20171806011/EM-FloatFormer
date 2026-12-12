import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset
open scoped Classical
noncomputable section
namespace Seam

/-- One common program, all starting states. Unsupported peaks are canonical zeros.
The observer's row need not identify the state used to index a kernel. -/
structure Kernel (I J D : Type) [Fintype J] where
  p : I → J → ℝ
  nn : ∀ i j, 0 ≤ p i j
  norm : ∀ i, ∑ j, p i j = 1
  ok : I → Prop
  loss : I → ℝ
  peak : I → J → D → ℕ
  empty : ∀ i j d, p i j = 0 → peak i j d = 0

variable {I J K L D : Type} [Fintype J] [Fintype K] [Fintype L]

theorem nonneg_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x * y ↔ 0 < x ∧ 0 < y := by
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne hx (fun e => by rw [← e, zero_mul] at h; exact (lt_irrefl _ h)),
           lt_of_le_of_ne hy (fun e => by rw [← e, mul_zero] at h; exact (lt_irrefl _ h))⟩
  · exact fun h => mul_pos h.1 h.2

theorem kernel_ext {A B : Kernel I J D}
    (hp : ∀ i j, A.p i j = B.p i j) (ho : ∀ i, A.ok i ↔ B.ok i)
    (he : ∀ i, A.loss i = B.loss i)
    (hc : ∀ i j d, 0 < A.p i j → A.peak i j d = B.peak i j d) : A = B := by
  have h₁ : A.p = B.p := funext fun i => funext (hp i)
  have h₂ : A.ok = B.ok := funext fun i => propext (ho i)
  have h₃ : A.loss = B.loss := funext he
  have h₄ : A.peak = B.peak := by
    funext i j d
    rcases (A.nn i j).eq_or_lt with hz | hz
    · rw [A.empty i j d hz.symm, B.empty i j d ((hp i j).symm.trans hz.symm)]
    exact hc i j d hz
  cases A
  cases B
  simp_all only

def through (A : Kernel I J D) (B : Kernel J K D) (i : I) (k : K) : Finset J :=
  univ.filter fun j => 0 < A.p i j ∧ 0 < B.p j k

theorem through_iff (A : Kernel I J D) (B : Kernel J K D) (i : I) (k : K) (j : J) :
    j ∈ through A B i k ↔ 0 < A.p i j ∧ 0 < B.p j k := by
  simp [through]

theorem mass_positive (A : Kernel I J D) (B : Kernel J K D) (i : I) (k : K) :
    0 < ∑ j, A.p i j * B.p j k ↔ (through A B i k).Nonempty := by
  rw [sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (A.nn i j) (B.nn j k))]
  simp only [mem_univ, true_and, Finset.Nonempty, through_iff]
  exact exists_congr fun j => nonneg_product (A.nn i j) (B.nn j k)

def serial (A : Kernel I J D) (B : Kernel J K D) : Kernel I K D where
  p i k := ∑ j, A.p i j * B.p j k
  nn i k := sum_nonneg fun j _ => mul_nonneg (A.nn i j) (B.nn j k)
  norm i := by
    rw [sum_comm]
    simp only [← mul_sum, B.norm, mul_one, A.norm]
  ok i := A.ok i ∧ ∀ j, 0 < A.p i j → B.ok j
  loss i := A.loss i + ∑ j, A.p i j * B.loss j
  peak i k d := (through A B i k).sup fun j => A.peak i j d + B.peak j k d
  empty i k d h := by
    have hm : ¬(through A B i k).Nonempty := by
      rw [← mass_positive, h]
      exact lt_irrefl _
    rw [not_nonempty_iff_eq_empty.mp hm]
    rfl

infixl:70 " ⋄ " => serial

theorem serial_pos (A : Kernel I J D) (B : Kernel J K D) (i : I) (k : K) :
    0 < (A ⋄ B).p i k ↔ ∃ j, 0 < A.p i j ∧ 0 < B.p j k := by
  change 0 < ∑ j, A.p i j * B.p j k ↔ _
  rw [mass_positive]
  simp only [Finset.Nonempty, through_iff]

theorem peak_bound (A : Kernel I J D) (B : Kernel J K D) (i : I) (k : K) (d : D) (b : ℕ) :
    (A ⋄ B).peak i k d ≤ b ↔
      ∀ j, 0 < A.p i j → 0 < B.p j k → A.peak i j d + B.peak j k d ≤ b := by
  simp only [serial, Finset.sup_le_iff, through_iff, and_imp]

theorem peak_via (A : Kernel I J D) (B : Kernel J K D)
    {i : I} {j : J} {k : K} (d : D) (ha : 0 < A.p i j) (hb : 0 < B.p j k) :
    A.peak i j d + B.peak j k d ≤ (A ⋄ B).peak i k d :=
  (peak_bound A B i k d _).mp le_rfl j ha hb

theorem peak_witness (A : Kernel I J D) (B : Kernel J K D)
    {i : I} {k : K} (d : D) (h : 0 < (A ⋄ B).p i k) :
    ∃ j, 0 < A.p i j ∧ 0 < B.p j k ∧ (A ⋄ B).peak i k d = A.peak i j d + B.peak j k d := by
  have hn := (mass_positive A B i k).mp h
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup _ hn (fun j => A.peak i j d + B.peak j k d)
  exact ⟨j, ((through_iff A B i k j).mp hj).1, ((through_iff A B i k j).mp hj).2, he⟩

theorem serial_assoc (A : Kernel I J D) (B : Kernel J K D) (C : Kernel K L D) :
    (A ⋄ B) ⋄ C = A ⋄ (B ⋄ C) := by
  apply kernel_ext
  · intro i l
    simp only [serial, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  · intro i
    change (A.ok i ∧ ∀ j, 0 < A.p i j → B.ok j) ∧
      (∀ k, 0 < (A ⋄ B).p i k → C.ok k) ↔
      A.ok i ∧ ∀ j, 0 < A.p i j → B.ok j ∧ ∀ k, 0 < B.p j k → C.ok k
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨ha, fun j h => ⟨hb j h, fun k g =>
        hc k ((serial_pos A B i k).mpr ⟨j,h,g⟩)⟩⟩
    · rintro ⟨ha,hb⟩
      refine ⟨⟨ha,fun j h => (hb j h).1⟩,?_⟩
      intro k h
      obtain ⟨j,f,g⟩ := (serial_pos A B i k).mp h
      exact (hb j f).2 k g
  · intro i
    simp only [serial, mul_add, sum_add_distrib, sum_mul, mul_sum, mul_assoc, add_assoc]
    rw [sum_comm (f := fun k j => A.p i j * (B.p j k * C.loss k))]
  · intro i l d _
    apply le_antisymm
    · apply (peak_bound _ _ _ _ _ _).mpr
      intro k hab hc
      obtain ⟨j,ha,hb,he⟩ := peak_witness A B d hab
      have hbc := (serial_pos B C j l).mpr ⟨k,hb,hc⟩
      rw [he, Nat.add_assoc]
      exact le_trans (Nat.add_le_add_left (peak_via B C d hb hc) _) (peak_via A (B ⋄ C) d ha hbc)
    · apply (peak_bound _ _ _ _ _ _).mpr
      intro j ha hbc
      obtain ⟨k,hb,hc,he⟩ := peak_witness B C d hbc
      have hab := (serial_pos A B i k).mpr ⟨j,ha,hb⟩
      rw [he, ← Nat.add_assoc]
      exact le_trans (Nat.add_le_add_right (peak_via A B d ha hb) _) (peak_via (A ⋄ B) C d hab hc)

def wire (J D : Type) [Fintype J] : Kernel J J D where
  p i j := if i = j then 1 else 0
  nn _ _ := by split <;> norm_num
  norm i := by simp
  ok _ := True
  loss _ := 0
  peak _ _ _ := 0
  empty _ _ _ _ := rfl

theorem wire_pos (i j : J) : 0 < (wire J D).p i j ↔ i = j := by
  by_cases h : i = j <;> simp [wire,h]

theorem after_wire (A : Kernel I J D) : A ⋄ wire J D = A := by
  apply kernel_ext
  · intro i j
    simp [serial, wire, mul_ite]
  · intro i
    simp [serial, wire]
  · intro i
    simp [serial, wire]
  · intro i j d h
    obtain ⟨k,_,hw,he⟩ := peak_witness A (wire J D) d h
    have e := (wire_pos (D := D) k j).mp hw
    rw [he,e]
    simp [wire]

theorem before_wire (A : Kernel J K D) : wire J D ⋄ A = A := by
  apply kernel_ext
  · intro j k
    simp [serial, wire, ite_mul]
  · intro j
    change (True ∧ ∀ i, 0 < (wire J D).p j i → A.ok i) ↔ _
    simp only [wire_pos, true_and]
    exact ⟨fun h => h j rfl, fun h _ e => e ▸ h⟩
  · intro j
    simp [serial, wire, ite_mul]
  · intro j k d h
    obtain ⟨i,hw,_,he⟩ := peak_witness (wire J D) A d h
    have e := (wire_pos (D := D) j i).mp hw
    rw [he,e]
    simp [wire]

end Seam

#print axioms Seam.nonneg_product
#print axioms Seam.kernel_ext
#print axioms Seam.through_iff
#print axioms Seam.mass_positive
#print axioms Seam.serial_pos
#print axioms Seam.peak_bound
#print axioms Seam.peak_via
#print axioms Seam.peak_witness
#print axioms Seam.serial_assoc
#print axioms Seam.wire_pos
#print axioms Seam.after_wire
#print axioms Seam.before_wire
