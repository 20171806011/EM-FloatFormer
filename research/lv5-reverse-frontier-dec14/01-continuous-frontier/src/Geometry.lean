import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Function
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace QueryFrontier
open scoped Classical
variable {J : Type} {A : J → Type}

def axisRectangle (c : ∀ j, A j → Prop) (x : ∀ j, A j) : Prop :=
  ∀ j, c j (x j)

theorem supports_unchanged {X : Type} {p w : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ x, 0 < w x) (x : X) :
    0 < p x * w x ↔ 0 < p x := by
  refine ⟨fun h => ?_,fun h => mul_pos h (hw x)⟩
  by_contra hn
  have hz := (hp x).antisymm' (not_lt.mp hn)
  simp [hz] at h

theorem product_support [Fintype J] (p : ∀ j, A j → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (x : ∀ j, A j) :
    0 < ∏ j, p j (x j) ↔ axisRectangle (fun j y => 0 < p j y) x := by
  constructor
  · intro h j
    have hn := Finset.prod_ne_zero_iff.mp h.ne' j (Finset.mem_univ j)
    exact (hp j (x j)).lt_of_ne (Ne.symm hn)
  · intro h
    exact Finset.prod_pos (fun j _ => h j)

theorem posterior_rectangle [Fintype J] {f w : (∀ j, A j) → ℝ}
    (p : ∀ j, A j → ℝ) (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 < w x)
    (hp : ∀ j x, 0 ≤ p j x)
    (hfac : ∀ x, f x * w x = ∏ j, p j (x j)) :
    ∀ x, 0 < f x ↔ axisRectangle (fun j y => 0 < p j y) x := by
  intro x
  rw [← supports_unchanged hf hw,hfac,product_support p hp]

theorem miss_coord {c : ∀ j, A j → Prop} {x : ∀ j, A j}
    {j : J} (a : A j) (ha : ¬c j a) :
    ¬axisRectangle c (Function.update x j a) := by
  intro h
  exact ha (by simpa using h j)

theorem complement_ne_rectangle {c d : ∀ j, A j → Prop} {x : ∀ j, A j}
    (hx : axisRectangle c x) {i j : J} (hij : i ≠ j) (a : A i) (b : A j)
    (ha : ¬ c i a) (hb : ¬ c j b) :
    ¬ ∀ y, axisRectangle d y ↔ ¬axisRectangle c y := by
  intro same
  have hA := (same (Function.update x i a)).mpr (miss_coord (x:=x) a ha)
  have hB := (same (Function.update x j b)).mpr (miss_coord (x:=x) b hb)
  apply ((same x).mp ?_) hx
  intro k
  by_cases hk : k = i
  · exact (by simpa only [Function.update_of_ne (hk.trans_ne hij)] using hB k)
  · exact (by simpa only [Function.update_of_ne hk] using hA k)

theorem quotient_width {H L : Type} [Fintype H] [Fintype L] {D : Type}
    (q : H → L) (belief : H → D) (inj : Function.Injective belief)
    (suff : ∀ x y, q x = q y → belief x = belief y) :
    Fintype.card H ≤ Fintype.card L :=
  Fintype.card_le_of_injective q (fun _ _ h => inj (suff _ _ h))

theorem collide {H L : Type} [Fintype H] [Fintype L] (q : H → L)
    (h : Fintype.card L < Fintype.card H) :
    ∃ x y, x ≠ y ∧ q x = q y := by
  by_contra! hn
  exact (not_le_of_gt h) (Fintype.card_le_of_injective q (fun _ _ hxy => by_contra fun hne => hn _ _ hne hxy))

theorem factor_gap {μ α q r : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hα : α=μ/16)
    (hq : 0 ≤ q) (h : μ ≤ |q-1|) (hr₁ : 1-2*α ≤ r) (hr₂ : r ≤ 1+3*α) :
    μ/2 ≤ |q*r-1| := by
  have hα0 : 0 ≤ α := by linarith
  have hn : 0 ≤ 1-2*α := by linarith
  rcases le_or_gt 1 q with hp|hm
  · rw [abs_of_nonneg (sub_nonneg.mpr hp)] at h
    have hl1 : (1+μ)*(1-2*α) ≤ q*r :=
      mul_le_mul (by linarith) hr₁ hn hq
    have hμa : μ*α ≤ α := by nlinarith
    have hh : μ/2 ≤ q*r-1 := by nlinarith only [hl1,hμa,hα]
    exact hh.trans (le_abs_self _)
  · rw [abs_of_neg (sub_neg.mpr hm)] at h
    have hl2 : q*r ≤ (1-μ)*(1+3*α) :=
      mul_le_mul (by linarith) hr₂ (by linarith only [hr₁,hn]) (by linarith)
    have hμa : 0 ≤ μ*α := mul_nonneg hμ.le hα0
    have hh : μ/2 ≤ -(q*r-1) := by nlinarith only [hl2,hμa,hα,hμ]
    exact hh.trans (neg_le_abs _)

theorem normalize_close {x y u α : ℝ} (hu : 0 < u) (hα : 0 ≤ α) (ha : α ≤ 1/16)
    (hx : |x-u| ≤ α*u) (hy : |y-u| ≤ α*u) :
    1-2*α ≤ y/x ∧ y/x ≤ 1+3*α := by
  obtain ⟨hxlo,hxhi⟩ := abs_le.mp hx
  obtain ⟨hylo,hyhi⟩ := abs_le.mp hy
  have hαu : 0 ≤ α*u := mul_nonneg hα hu.le
  have hlox : (1-α)*u ≤ x := by linarith
  have hp : 0 < x := (mul_pos (by linarith) hu).trans_le hlox
  have ht : 0 ≤ 1-2*α := by linarith
  have um : (1+3*α)*(1-α) ≥ 1+α := by
    have hprod : 0 ≤ α*(1-3*α) := mul_nonneg hα (by linarith)
    nlinarith
  have hup : (1+α)*u ≤ (1+3*α)*x := calc
    _ ≤ ((1+3*α)*(1-α))*u := mul_le_mul_of_nonneg_right um hu.le
    _ = (1+3*α)*((1-α)*u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlox (by linarith)
  have hd : (1-2*α)*x ≤ y := calc
    _ ≤ (1-2*α)*((1+α)*u) :=
      mul_le_mul_of_nonneg_left (by linarith only [hxhi]) ht
    _ = (1-α-2*α^2)*u := by ring
    _ ≤ (1-α)*u := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg α]) hu.le
    _ ≤ y := by linarith only [hylo]
  exact ⟨(le_div_iff₀ hp).mpr hd,
     (div_le_iff₀ hp).mpr (by linarith only [hyhi,hup])⟩

end QueryFrontier

