import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace RandomClock

/-! Stationary random rows, products on a fixed boundary path, and a
surviving rectangle where every remaining row has large success. -/
namespace Boundary

section Kernel
variable {M U : Type} [Fintype M] [DecidableEq M]

def run (K : M → U → M → ℝ) : M → List U → M → ℝ
  | m, [], z => if m = z then 1 else 0
  | m, u::us, z => ∑ p, K m u p * run K p us z

theorem run_nonneg (K : M → U → M → ℝ)
    (nonneg : ∀ m u p, 0 ≤ K m u p) (m : M) (w : List U) (z : M) :
    0 ≤ run K m w z := by
  induction w generalizing m with
  | nil => simp only [run]; split <;> norm_num
  | cons u us ih =>
    exact sum_nonneg (fun p _ => mul_nonneg (nonneg m u p) (ih p))

theorem run_total (K : M → U → M → ℝ)
    (row : ∀ m u, ∑ p, K m u p = 1) (m : M) (w : List U) :
    ∑ z, run K m w z = 1 := by
  induction w generalizing m with
  | nil => simp [run]
  | cons u us ih =>
    simp only [run]
    rw [sum_comm]
    simp only [← mul_sum, ih, mul_one, row]

theorem run_append (K : M → U → M → ℝ)
    (m : M) (w v : List U) (z : M) :
    run K m (w++v) z = ∑ p, run K m w p * run K p v z := by
  induction w generalizing m with
  | nil => simp [run]
  | cons u us ih =>
    simp only [List.cons_append, run, ih, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

end Kernel

section Boxes
variable {I A : Type} [Fintype I] [DecidableEq I]

def box (R : I → Finset A) : Finset (I → A) :=
  Fintype.piFinset (δ := fun _ => A) R

theorem restricted_mass (w : I → A → ℝ) (R : I → Finset A) :
    (∑ x ∈ box R, ∏ i, w i (x i)) = ∏ i, ∑ a ∈ R i, w i a := by
  exact (prod_univ_sum (κ := fun _ => A) R w).symm

/-- This specializes to w i a = P(block word a) times the transition
probability between two fixed physical boundary labels. Normalization
after conditioning on every boundary still leaves a product. -/
theorem conditional_product (w : I → A → ℝ) (R : I → Finset A) (z : I → A) :
    (∏ i, w i (z i)) / (∑ x ∈ box R, ∏ i, w i (x i)) =
      ∏ i, (w i (z i) / ∑ a ∈ R i, w i a) := by
  rw [restricted_mass,prod_div_distrib]

variable [Fintype A]

theorem boundary_words {M U : Type} [Fintype M] [DecidableEq M]
    (K : M → U → M → ℝ) (P : I → A → ℝ) (w : I → A → List U)
    (m z : I → M) (v : I → A) :
    (∏ i, (P i (v i) * run K (m i) (w i (v i)) (z i))) /
      (∑ x : I → A, ∏ i, (P i (x i) * run K (m i) (w i (x i)) (z i))) =
    ∏ i, (P i (v i) * run K (m i) (w i (v i)) (z i)) /
      (∑ a, P i a * run K (m i) (w i a) (z i)) := by
  have r := conditional_product
    (fun i a => P i a * run K (m i) (w i a) (z i)) (fun _ => univ) v
  simpa only [box,Fintype.piFinset_univ] using r

theorem coordinate_mass (w : I → A → ℝ) (R : I → Finset A)
    (pos : ∀ i a, 0 ≤ w i a) (row : ∀ i, ∑ a, w i a = 1) (j : I) :
    (∑ x ∈ box R, ∏ i, w i (x i)) ≤ ∑ a ∈ R j, w j a := by
  let p := fun i => ∑ a ∈ R i, w i a
  have pp : ∀ i, 0 ≤ p i := fun i => sum_nonneg (fun a _ => pos i a)
  have pu : ∀ i, p i ≤ 1 := by
    intro i
    exact (sum_le_univ_sum_of_nonneg (s := R i) (pos i)).trans_eq (row i)
  rw [restricted_mass]
  change (∏ i, p i) ≤ p j
  rw [← mul_prod_erase _ _ (mem_univ j)]
  exact mul_le_of_le_one_right (pp j)
    (prod_le_one₀ (fun i _ => pp i) (fun i _ => pu i))

variable [DecidableEq A]

omit [Fintype A] in
theorem crop (R : I → Finset A) (j : I) (a : A) :
    box (Function.update R j ((R j).erase a)) =
      (box R).filter (fun x => ¬x j = a) := by
  ext x
  simp only [box, Fintype.mem_piFinset,mem_filter]
  constructor
  · intro h
    have h1 := h j
    rw [Function.update_self,mem_erase] at h1
    refine ⟨?_, h1.1⟩
    intro i
    by_cases hji : i = j
    · subst i; exact h1.2
    · simpa [Function.update_of_ne hji] using h i
  · rintro ⟨h,ne⟩ i
    by_cases hji : i = j
    · subst i; simpa using And.intro ne (h j)
    · simpa [Function.update_of_ne hji] using h i

/-- Maximize successful mass minus two thirds of mass over rectangles.
This is an alternative to trimming one conditional slice at a time. -/
theorem keep_rectangle (w : I → A → ℝ) (success : (I → A) → ℝ)
    (pos : ∀ i a, 0 ≤ w i a) (row : ∀ i, ∑ a, w i a = 1)
    (cap : ∀ x, success x ≤ ∏ i, w i (x i))
    (ok : 3/4 ≤ ∑ x, success x) :
    ∃ R : I → Finset A,
      1/4 ≤ (∑ x ∈ box R, ∏ i, w i (x i)) ∧
      (∀ i, 1/4 ≤ ∑ a ∈ R i, w i a) ∧
      3/4 * (∑ x ∈ box R, ∏ i, w i (x i)) ≤ (∑ x ∈ box R, success x) ∧
      ∀ i a, 2/3 * (∑ x ∈ box R with x i = a, ∏ j, w j (x j)) ≤
        ∑ x ∈ box R with x i = a, success x := by
  let wt (x : I → A) := ∏ i, w i (x i)
  let val (x : I → A) := success x - 2/3 * wt x
  let obj (R : I → Finset A) := ∑ x ∈ box R, val x
  obtain ⟨R,_,maximal⟩ := exists_max_image univ obj univ_nonempty
  have all : (∑ x, wt x) = 1 := by
    unfold wt
    rw [← Fintype.prod_sum (κ := fun _ => A) w]
    simp [row]
  have lower : 1/12 ≤ ∑ x ∈ box R, val x := by
    have h := maximal (fun _ => univ) (mem_univ _)
    simp only [obj,box,Fintype.piFinset_univ] at h
    apply le_trans _ h
    unfold val
    rw [sum_sub_distrib,← mul_sum,all]
    linarith
  have upper : (∑ x ∈ box R, wt x) ≤ 1 :=
    (sum_le_univ_sum_of_nonneg
      (s := box R) (f := wt) (fun x => prod_nonneg (fun i _ => pos _ _))).trans_eq all
  have inside : (∑ x ∈ box R, success x) ≤ ∑ x ∈ box R, wt x :=
    sum_le_sum (fun x _ => cap x)
  unfold val at lower
  rw [sum_sub_distrib,← mul_sum] at lower
  have retained : 1/4 ≤ ∑ x ∈ box R, wt x := by linarith
  refine ⟨R, retained, fun i => retained.trans (coordinate_mass w R pos row i), ?_, ?_⟩
  · change 3/4 * (∑ x ∈ box R, wt x) ≤ _
    linarith
  · intro i a
    have m := maximal (Function.update R i ((R i).erase a)) (mem_univ _)
    simp only [obj,crop] at m
    have add := sum_filter_add_sum_filter_not (box R) (fun x => x i = a) val
    have nonneg : 0 ≤ ∑ x ∈ box R with x i = a, val x := by
      linarith only [m,add]
    unfold val wt at nonneg
    rw [sum_sub_distrib,← mul_sum] at nonneg
    exact sub_nonneg.mp nonneg

end Boxes

theorem atom_after_trim {p q a R joint z : ℝ}
    (hx : 0 ≤ z) (aa : 0 ≤ a) (rr : 0 ≤ R)
    (pm : 1 ≤ 10000*p*q) (pa : 1 ≤ 10000*a) (pr : 1 ≤ 4*R)
    (eq : joint = p*a*R*z) :
    z ≤ 4*10000^2*q*joint := by
  rw [eq]
  have m := mul_le_mul_of_nonneg_right pm (mul_nonneg (mul_nonneg aa rr) hx)
  have n := mul_le_mul_of_nonneg_right pa (mul_nonneg rr hx)
  have t := mul_le_mul_of_nonneg_right pr hx
  nlinarith only [m,n,t]

end Boundary
end RandomClock

#print axioms RandomClock.Boundary.run_nonneg
#print axioms RandomClock.Boundary.run_total
#print axioms RandomClock.Boundary.run_append
#print axioms RandomClock.Boundary.restricted_mass
#print axioms RandomClock.Boundary.conditional_product
#print axioms RandomClock.Boundary.boundary_words
#print axioms RandomClock.Boundary.coordinate_mass
#print axioms RandomClock.Boundary.crop
#print axioms RandomClock.Boundary.keep_rectangle
#print axioms RandomClock.Boundary.atom_after_trim
