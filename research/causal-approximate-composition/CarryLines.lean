import CarryPlan
import CarryGrid
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {V W : Risk}

/-- A finite maximum of marked scores. Each score has positive right
probability whenever its left probability is positive. -/
structure Lines (V : Risk) (a b : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i ∧ 0 ≤ b i
  bounded : ∀ i, a i ≤ 1 ∧ b i ≤ 1
  shared : ∀ i, 0 < a i → 0 < b i
  zero : ∃ i, a i = 0 ∧ b i = 0
  all : ∃ i, a i = 1 ∧ b i = 1
  lower : ∀ i u v, u*a i-v*b i ≤ V u v
  exactAt : ∀ u v, ∃ i, V u v = u*a i-v*b i

def FiniteMax (V : Risk) := ∃ (I : Type) (_ : Fintype I) (a b : I → ℝ), Lines V a b

theorem two_lines : FiniteMax endRisk := by
  let a (i : Bool) : ℝ := if i then 1 else 0
  refine ⟨Bool,inferInstance,a,a,?_,?_,fun _ h => h,⟨false,rfl,rfl⟩,⟨true,rfl,rfl⟩,?_,?_⟩
  · intro i; cases i <;> norm_num [a]
  · intro i; cases i <;> norm_num [a]
  · intro i u v
    cases i
    · simpa [a,endRisk] using pp_nonneg (u-v)
    · simpa [a,endRisk] using pp_large (u-v)
  · intro u v
    rcases le_total u v with h|h
    · exact ⟨false,by simp [a,endRisk,pp_zero _ (sub_nonpos.mpr h)]⟩
    · exact ⟨true,by simp [a,endRisk,pp_id _ (sub_nonneg.mpr h)]⟩

theorem merge_lines (s : FiniteMax V) (t : FiniteMax W) : FiniteMax (pointmax V W) := by
  obtain ⟨I,g,a,b,h⟩ := s
  obtain ⟨J,d,x,y,k⟩ := t
  obtain ⟨i,e,f⟩ := h.zero
  obtain ⟨j,r,z⟩ := h.all
  refine ⟨I ⊕ J,inferInstance,Sum.elim a x,Sum.elim b y,?_,?_,?_,
    ⟨.inl i,e,f⟩,⟨.inl j,r,z⟩,?_,?_⟩
  · exact fun m => Sum.rec (motive := fun m => 0 ≤ Sum.elim a x m ∧ 0 ≤ Sum.elim b y m)
      h.nonneg k.nonneg m
  · intro m; cases m with
    | inl w => exact h.bounded w
    | inr w => exact k.bounded w
  · intro m; cases m with
    | inl w => exact h.shared w
    | inr w => exact k.shared w
  · intro m u v
    cases m with
    | inl w => exact (h.lower w u v).trans (le_max_left _ _)
    | inr w => exact (k.lower w u v).trans (le_max_right _ _)
  · intro u v
    rcases le_total (V u v) (W u v) with l|l
    · obtain ⟨m,o⟩ := k.exactAt u v
      exact ⟨.inr m,(max_eq_right l).trans o⟩
    · obtain ⟨m,o⟩ := h.exactAt u v
      exact ⟨.inl m,(max_eq_left l).trans o⟩

theorem line_positive (A : Pair J) (s : Shared A) {a b : J → ℝ}
    (nb : ∀ j, 0 ≤ b j) (h : ∀ j, 0 < a j → 0 < b j)
    (v : 0 < value A.left a) : 0 < value A.right b := by
  have w : ∃ j, 0 < A.left.p j ∧ 0 < a j := by
    by_contra! r
    exact v.not_ge (sum_nonpos fun j _ => by
      rcases eq_or_lt_of_le (A.left.nn j) with e|e
      · rw [← e,zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos e.le (r j e))
  obtain ⟨j,d,e⟩ := w
  exact sum_pos' (fun i _ => mul_nonneg (A.right.nn i) (nb i))
    ⟨j,mem_univ _,mul_pos (s j d) (h j e)⟩

theorem extend_lines (A : Pair J) (s : Shared A) (d : FiniteMax V) :
    FiniteMax (step A V) := by
  obtain ⟨I,g,a,b,h⟩ := d
  let l (f : J → I) := value A.left (a ∘ f)
  let r (f : J → I) := value A.right (b ∘ f)
  have eq (f : J → I) (u v : ℝ) : u*l f-v*r f =
      ∑ j, ((u*A.left.p j)*a (f j) - (v*A.right.p j)*b (f j)) := by
    simp only [l,r,value,mul_sum,← sum_sub_distrib,Function.comp_apply,mul_assoc]
  obtain ⟨i,w,x⟩ := h.zero
  obtain ⟨j,y,z⟩ := h.all
  refine ⟨J → I,inferInstance,l,r,?_,?_,?_,⟨fun _ => i,?_,?_⟩,⟨fun _ => j,?_,?_⟩,?_,?_⟩
  · intro f
    exact ⟨val_nonneg _ (fun j => (h.nonneg (f j)).1),
      val_nonneg _ (fun j => (h.nonneg (f j)).2)⟩
  · intro f
    exact ⟨val_le _ (fun j => (h.bounded (f j)).1),
      val_le _ (fun j => (h.bounded (f j)).2)⟩
  · intro f
    exact line_positive A s (fun j => (h.nonneg (f j)).2) (fun j => h.shared (f j))
  · exact val_on _ _ (fun _ _ => w)
  · exact val_on _ _ (fun _ _ => x)
  · exact val_on _ _ (fun _ _ => y)
  · exact val_on _ _ (fun _ _ => z)
  · intro f u v
    rw [eq]
    exact sum_le_sum fun m _ => h.lower (f m) _ _
  · intro u v
    choose f k using fun m => h.exactAt (u*A.left.p m) (v*A.right.p m)
    exact ⟨f,(sum_congr rfl (fun m _ => k m)).trans (eq _ _ _).symm⟩

theorem plan_lines {t : Plan J} (r : Ready t) : FiniteMax (limit t) := by
  induction t with
  | stop => exact two_lines
  | take B _ h => exact extend_lines B r.1 (h r.2)
  | fork _ _ k h => exact merge_lines (k r.1) (h r.2)

end Carry

#print axioms Carry.two_lines
#print axioms Carry.merge_lines
#print axioms Carry.line_positive
#print axioms Carry.extend_lines
#print axioms Carry.plan_lines
