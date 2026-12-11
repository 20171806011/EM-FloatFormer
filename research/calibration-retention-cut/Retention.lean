import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Retention

def parity (x y : Bool) := xor x y

theorem xor_square (a b c d : Bool) :
    parity a b = parity c d ↔ parity a c = parity b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def obsEq {V : Type*} (R : V → V → Prop) (x y : V → Bool) : Prop :=
  ∀ i j, R i j → parity (x i) (x j) = parity (y i) (y j)

theorem same_iff_component {V : Type*} (R : V → V → Prop) (x y : V → Bool) :
    obsEq R x y ↔ ∀ i j, Relation.EqvGen R i j →
      parity (x i) (y i) = parity (x j) (y j) := by
  constructor
  · intro h i j path
    induction path with
    | rel a b hab => exact (xor_square _ _ _ _).mp (h a b hab)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h a b hab
    exact (xor_square _ _ _ _).mpr (h a b (.rel a b hab))

theorem const_edge_mask {V : Type*} (R : V → V → Prop) (x m : V → Bool)
    (h : ∀ i j, R i j → m i = m j) :
    obsEq R x (fun i => parity (x i) (m i)) := by
  intro i j hij
  change parity (x i) (x j) = parity (parity (x i) (m i)) (parity (x j) (m j))
  rw [h i j hij]
  cases x i <;> cases x j <;> cases m j <;> decide

theorem changed_named (xr xi m : Bool) :
   parity xr (parity xi m) = parity (parity xr xi) m := by
   cases xr <;> cases xi <;> cases m <;> decide

theorem retain_joint (a b m : Bool) :
    parity (parity a m) (parity b m) = parity a b := by
  cases a <;> cases b <;> cases m <;> decide

theorem known_flip_reverse (a m : Bool) : parity (parity a m) m = a := by
  cases a <;> cases m <;> decide

theorem known_flip_injective {I : Type*} (mask : I → Bool) :
    Function.Injective (fun x : I → Bool => fun i => parity (x i) (mask i)) := by
  intro x y h
  funext i
  have hh := congrArg (fun f : I → Bool => parity (f i) (mask i)) h
  simpa only [known_flip_reverse] using hh

theorem opposite_named (a : Bool) : parity a true ≠ a := by cases a <;> decide

-- Label none denotes the component of the reference. Labels some j
-- are all and only the non-reference components meeting a terminal.
def readMask {I : Type*} {h : ℕ} (base : I → Bool) (label : I → Option (Fin h))
    (free : Fin h → Bool) (i : I) : Bool :=
  parity (base i) ((label i).elim false free)

theorem masks_injective {I : Type*} {h : ℕ} (base : I → Bool)
    (label : I → Option (Fin h)) (hits : ∀ j, ∃ i, label i = some j) :
    Function.Injective (readMask base label) := by
  intro a b hab
  funext j
  obtain ⟨i, hi⟩ := hits j
  have eq := congrFun hab i
  simp only [readMask, hi, Option.elim] at eq
  cases hv : base i <;> cases ha : a j <;> cases hb : b j <;>
    simp_all [parity]

theorem projected_count {I : Type*} [Fintype I] {h : ℕ} (base : I → Bool)
    (label : I → Option (Fin h)) (hits : ∀ j, ∃ i, label i = some j) :
    (Finset.univ.image (readMask base label)).card = 2 ^ h := by
  classical
  rw [Finset.card_image_of_injective _ (masks_injective base label hits)]
  simp

theorem receipt_capacity {h q : ℕ} (enc : (Fin h → Bool) → (Fin q → Bool))
    (distinct : Function.Injective enc) : 2 ^ h ≤ (2 : ℕ) ^ q := by
  simpa using Fintype.card_le_of_injective enc distinct

-- For a partition into c positive sizes, write each as a_i+1.
-- Twice the retained within-part pair count is sum_i a_i(a_i+1).
def pairs2 (a : ℕ) := a*(a+1)

theorem pair_superadd (a b : ℕ) :
    pairs2 a + pairs2 b + 2*a*b = pairs2 (a+b) := by unfold pairs2; ring

theorem partition_bound (xs : List ℕ) :
    (xs.map pairs2).sum ≤ pairs2 xs.sum := by
  induction xs with
  | nil => simp [pairs2]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hh := pair_superadd a l.sum
    omega

theorem concentrated (u s : ℕ) :
    (((u :: List.replicate s 0).map pairs2).sum) = pairs2 u := by
  simp [pairs2]

-- Doubled minimum number of deleted clique comparisons for h splits.
def cost2 (k h : ℤ) := h*(2*k-h-1)

theorem clique_diff (k h : ℤ) :
    k*(k-1) - (k-h)*(k-h-1) = cost2 k h := by unfold cost2; ring

theorem incremental (k h : ℤ) :
    cost2 k h - cost2 k (h-1) = 2*(k-h) := by unfold cost2; ring

theorem bridge_switch (k h w : ℤ) :
    cost2 k h - (2*w+cost2 k (h-1)) = 2*(k-h-w) := by
  unfold cost2; ring

theorem bridge_first {k h w : ℤ} (hh : h+w < k) :
    2*w+cost2 k (h-1) < cost2 k h := by
  linarith [bridge_switch k h w]

theorem preserve_later {k h w : ℤ} (hh : k < h+w) :
    cost2 k h < 2*w+cost2 k (h-1) := by
  linarith [bridge_switch k h w]

theorem sixTerminal :
   (2*3+cost2 6 0 = 6) ∧ (cost2 6 1 = 10) ∧
   (cost2 6 4 = 28) ∧ (2*3+cost2 6 3 = 30) := by norm_num [cost2]

#print axioms xor_square
#print axioms same_iff_component
#print axioms const_edge_mask
#print axioms changed_named
#print axioms retain_joint
#print axioms known_flip_reverse
#print axioms known_flip_injective
#print axioms opposite_named
#print axioms masks_injective
#print axioms projected_count
#print axioms receipt_capacity
#print axioms pair_superadd
#print axioms partition_bound
#print axioms concentrated
#print axioms clique_diff
#print axioms incremental
#print axioms bridge_switch
#print axioms bridge_first
#print axioms preserve_later
#print axioms sixTerminal
end Retention
