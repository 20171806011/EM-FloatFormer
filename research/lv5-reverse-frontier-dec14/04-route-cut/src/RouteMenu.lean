import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! ROUTE-CUT. Real-valued encoder rows and a route-only experiment menu.
The four old input pairs have equal mass. E.a...d are the label probabilities
conditioned on (H,P)=(+,+),(+,-),(-,+),(-,-), in that order.
-/
noncomputable section
namespace Route
open Finset

structure Menu where
  neutral : ℝ
  hi : ℝ
  lo : ℝ
  consistent : 2 * neutral ≤ hi + lo

def delta (M : Menu) := (M.hi + M.lo)/2 - M.neutral

theorem delta_nn (M : Menu) : 0 ≤ delta M := by
  unfold delta
  linarith [M.consistent]

structure Port where
  u : ℝ
  v : ℝ

def Allowed (M : Menu) (p : Port) : Prop :=
  p.u ≤ M.hi ∧ p.v ≤ M.lo ∧ p.u + p.v ≤ 2*M.neutral

def support (M : Menu) (top bot : ℝ) :=
  M.neutral*(top+bot) + (M.hi-M.lo)/2*(top-bot) + delta M*|top-bot|

theorem cap (M : Menu) (p : Port) (ok : Allowed M p) {top bot : ℝ}
    (h : 0 ≤ top) (g : 0 ≤ bot) :
    p.u*top + p.v*bot ≤ support M top bot := by
  obtain ⟨hu,hv,hb⟩ := ok
  unfold support delta
  rcases le_total bot top with h1|h1
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith only [mul_le_mul_of_nonneg_right hb g,
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h1)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith only [mul_le_mul_of_nonneg_right hb h,
      mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h1)]

theorem fibre (a b c d : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    |a-b| + |c-d| + |a+b-(c+d)| ≤ 2 := by
  have h1 : |a-b| ≤ a+b := abs_le.mpr (by constructor <;> linarith)
  have h2 : |a-b| ≤ 2-a-b := abs_le.mpr (by constructor <;> linarith)
  have h3 : |c-d| ≤ c+d := abs_le.mpr (by constructor <;> linarith)
  have h4 : |c-d| ≤ 2-c-d := abs_le.mpr (by constructor <;> linarith)
  rcases le_total (c+d) (a+b) with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith

theorem genie_row (a b c d s t : ℝ)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    s*(a-b) + t*(c-d) ≤ |a-b| + |c-d| := by
  apply add_le_add
  · exact (le_abs_self _).trans (by
      rw [abs_mul]; simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hs (abs_nonneg (a-b))))
  · exact (le_abs_self _).trans (by
      rw [abs_mul]; simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right ht (abs_nonneg (c-d))))

structure Encoder (I : Type) [Fintype I] where
  a : I → ℝ
  b : I → ℝ
  c : I → ℝ
  d : I → ℝ
  bound : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1) ∧
    (0 ≤ c i ∧ c i ≤ 1) ∧ (0 ≤ d i ∧ d i ≤ 1)
  sum : (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧ (∑ i, c i) = 1 ∧ (∑ i, d i) = 1

variable {I : Type} [Fintype I]

def top (E : Encoder I) (i : I) := E.a i + E.b i
def bot (E : Encoder I) (i : I) := E.c i + E.d i
def skew (E : Encoder I) (i : I) := top E i - bot E i
def genie (E : Encoder I) (i : I) := |E.a i - E.b i| + |E.c i - E.d i|

theorem balance (E : Encoder I) :
    (∑ i, (top E i + bot E i)) = 4 ∧ (∑ i, skew E i) = 0 := by
  obtain ⟨a,b,c,d⟩ := E.sum
  norm_num [skew,top,bot,sum_add_distrib,sum_sub_distrib,a,b,c,d]

theorem genie_cap (E : Encoder I) : ∑ i, genie E i ≤ 4 := by
  rw [← (balance E).1]
  apply sum_le_sum
  intro i _
  obtain ⟨a,b,c,d⟩ := E.bound i
  unfold genie top bot
  apply add_le_add <;> apply abs_le.mpr <;> constructor <;> linarith

theorem skew_cap (E : Encoder I) : ∑ i, |skew E i| ≤ 4 := by
  rw [← (balance E).1]
  apply sum_le_sum
  intro i _
  obtain ⟨a,b,c,d⟩ := E.bound i
  unfold skew top bot
  apply abs_le.mpr
  constructor <;> linarith

theorem joint (E : Encoder I) :
    (∑ i, genie E i) + (∑ i, |skew E i|) ≤ 2 * (Fintype.card I : ℝ) := by
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _i : I, (2:ℝ) := by
        apply sum_le_sum
        intro i _
        obtain ⟨a,b,c,d⟩ := E.bound i
        exact fibre _ _ _ _ a b c d
    _ = _ := by simp [mul_comm]

theorem support_cap (E : Encoder I) (M : Menu) (p : I → Port)
    (ok : ∀ i, Allowed M (p i)) :
    (∑ i, ((p i).u*top E i + (p i).v*bot E i)) ≤
       4*M.neutral + delta M*(∑ i, |skew E i|) := by
  calc
    _ ≤ ∑ i, support M (top E i) (bot E i) := by
        apply sum_le_sum
        intro i _
        obtain ⟨a,b,c,d⟩ := E.bound i
        exact cap M _ (ok i) (add_nonneg a.1 b.1) (add_nonneg c.1 d.1)
    _ = _ := by
        simp only [support,sum_add_distrib,← mul_sum]
        have hs := (balance E).2
        unfold skew at hs ⊢
        rw [← sum_add_distrib,(balance E).1,hs]
        ring

theorem prices (x y k a b : ℝ) (hx : x ≤ 4) (hy : y ≤ 4) (h : x+y ≤ 2*k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*x+b*y)/4 ≤ min (a+b) (max a b + (k/2-1)*min a b) := by
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  rcases le_total b a with hba|hab
  · rw [max_eq_left hba,min_eq_right hba]
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left h hb]
  · rw [max_eq_right hab,min_eq_left hab]
    linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left h ha]

def revenue (E : Encoder I) (p : I → Port) (x : I → ℝ) (A B : ℝ) :=
  (A*(∑ i, x i) + B*(∑ i, ((p i).u*top E i + (p i).v*bot E i)))/4

theorem converse (E : Encoder I) (M : Menu) (p : I → Port) (x : I → ℝ)
    (ok : ∀ i, Allowed M (p i)) (gx : ∀ i, x i ≤ genie E i)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    revenue E p x A B ≤ B*M.neutral +
    min (A+B*delta M) (max A (B*delta M) +
       ((Fintype.card I : ℝ)/2-1)*min A (B*delta M)) := by
  have h1 : (∑ i, x i) ≤ ∑ i, genie E i := sum_le_sum (fun i _ => gx i)
  have h2 := support_cap E M p ok
  have h3 := prices _ _ _ _ _ (genie_cap E) (skew_cap E) (joint E)
     ha (mul_nonneg hb (delta_nn M))
  unfold revenue
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb,h3]

theorem one_name (E : Encoder I) [Unique I] (M : Menu) (p : I → Port) (x : I → ℝ)
    (ok : ∀ i, Allowed M (p i)) (gx : ∀ i, x i ≤ genie E i)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    revenue E p x A B ≤ B*M.neutral := by
  obtain ⟨a,b,c,d⟩ := E.sum
  simp only [Fintype.sum_unique] at a b c d
  have h1 := gx default
  have h2 := (ok default).2.2
  simp [genie,a,b,c,d] at h1
  simp only [revenue,Fintype.sum_unique,top,bot,a,b,c,d]
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha h1,mul_le_mul_of_nonneg_left h2 hb]

end Route
