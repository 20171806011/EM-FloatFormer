import Binary
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

noncomputable section
namespace Near
open Finset
open scoped Classical

theorem signature_margin {a b x y D : ℝ} (hd : 0 < D)
    (hx : |x-a| ≤ 1/(4*D)) (hy : |y-b| ≤ 1/(4*D))
    (hc : 1/D ≤ |a-b|) (hp : 0 < x) (hq : 0 < y) (hs : x+y ≤ 1) :
    1/(16*D^2) ≤ weight x y := by
  have he : |a-b| ≤ |x-a| + |x-y| + |y-b| := by
    rw [abs_sub_comm x a]
    apply le_trans _ (add_le_add_left (abs_add_le (a-x) (x-y)) |y-b|)
    rw [show a-x+(x-y) = a-y by ring]
    exact le_trans (le_of_eq (congrArg abs (show a-b = a-y+(y-b) by ring))) (abs_add_le _ _)
  have h : 1/(2*D) ≤ |x-y| := by
    rw [show 1/(2*D)=1/D-1/(4*D)-1/(4*D) by field_simp; ring]
    linarith only [he,hx,hy,hc]
  rw [show 1/(16*D^2)=(1/(2*D))^2/4 by field_simp; ring]
  exact pair_floor hp hq hs (by positivity) h

theorem good_restriction {I : Type} [Fintype I] {w k : I → ℝ}
    {D : ℝ} (hd : 0 < D) (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, 0 ≤ k i)
    (bad : Finset I) (hb : ∀ i ∈ bad, 1/(16*D^2) ≤ k i) :
    (∑ i ∈ bad, w i) ≤ 16*D^2*∑ i, w i*k i := by
  have h : ∑ i ∈ bad, w i*(1/(16*D^2)) ≤ ∑ i, w i*k i := by
    apply le_trans (sum_le_sum (s := bad) (fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hw i)))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hw i) (hk i))
  rw [← sum_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  rw [mul_comm (16*D^2)]
  exact h

theorem one_good_set {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (bad : J → Finset I) {δ : ℝ}
    (hb : ∀ j, ∑ i ∈ bad j, w i ≤ δ) :
    (∑ i ∈ univ.biUnion bad, w i) ≤ Fintype.card J * δ := by
  have ht := sum_le_sum (s := univ) (fun j _ => hb j)
  have he : ∀ j, (∑ i ∈ bad j, w i) = ∑ i, if i ∈ bad j then w i else 0 := by
    intro j
    rw [← sum_filter]
    simp
  simp only [he,sum_const,nsmul_eq_mul,card_univ] at ht
  rw [sum_comm] at ht
  apply le_trans _ ht
  refine LE.le.trans (b := ∑ i ∈ univ.biUnion bad, ∑ j, if i ∈ bad j then w i else 0) ?_ ?_
  · apply sum_le_sum
    intro i hi
    obtain ⟨j, hj, he⟩ := mem_biUnion.mp hi
    have h := single_le_sum (s := (univ : Finset J)) (f := fun j => if i ∈ bad j then w i else 0)
      (fun _ _ => by split <;> simp [hw]) hj
    simpa [he] using h
  · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    exact sum_nonneg (fun _ _ => by split <;> simp [hw])

theorem leaves_good {p q u : ℝ} (hu : 0 < u) (hp : |p-u/8| ≤ (u/8)/1024)
    (hq : |q-u| ≤ u/1024) : 0 < q ∧ 3/25 < p/q := by
  obtain ⟨_, hq'⟩ := abs_le.mp hq
  have hqp : 0 < q := by linarith [(abs_le.mp hq).1]
  exact ⟨hqp, (lt_div_iff₀ hqp).mpr (by linarith [(abs_le.mp hp).1])⟩

theorem two_answer_good {p q u : ℝ} (hu : 0 < u)
    (hp : |p-u/4| ≤ (u/4)/1024)
    (hq : |q-u| ≤ u/1024) : 0 < q ∧ 6/25 < p/q := by
  have hqp : 0 < q := by linarith [(abs_le.mp hq).1]
  exact ⟨hqp, (lt_div_iff₀ hqp).mpr (by linarith [(abs_le.mp hp).1,(abs_le.mp hq).2])⟩

theorem two_answer_forbidden {x y p : ℝ} (hp : 249/1000 ≤ p) (hp' : p ≤ 251/1000)
    (hx : 6/25 < x) (hy : 6/25 < y) : x+y ≠ 2*p*(1-p) := by
  have h := mul_le_mul hp' (by linarith : 1-p ≤ 751/1000) (by linarith) (by norm_num)
  linarith

theorem more_than_half {x p r : ℝ} (hp : 249/1000 ≤ p) (hp' : p ≤ 251/1000)
    (hx : 3/25 < x) (he : x=(1-r)*p^2*(1-p)+r*p*(1-p)^2) :
    1/2 < r := by
  have h : p*(1-p) ≤ (251/1000)*(751/1000) :=
    mul_le_mul hp' (by linarith) (by linarith) (by norm_num)
  have h₀ : 0 < p*(1-p)*(1-2*p) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  by_contra! h'
  linarith only [he,h,hx,mul_nonneg (sub_nonneg.mpr h') h₀.le]

theorem meets {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) {a b : Finset I}
    (ha : 1/2 < ∑ i ∈ a, w i) (hb : 1/2 < ∑ i ∈ b, w i) :
    ∃ i, i∈a ∧ i∈b := by
  by_contra! hn
  have hu : (∑ i ∈ a∪b, w i) ≤ ∑ i, w i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)
  rw [sum_union (disjoint_left.mpr hn),h] at hu
  linarith

theorem disjoint_tight {P L : Type} [Fintype P] [Fintype L]
    (child : P → Finset L) (h₁ : ∀ p, 7 ≤ (child p).card)
    (h₂ : ∀ p q : P, p ≠ q → Disjoint (child p) (child q))
    (hcap : Fintype.card L ≤ 7*Fintype.card P) :
    ∀ p, (child p).card = 7 := by
  have h : (∑ p, (child p).card) ≤ 7*Fintype.card P := by
    have e := card_biUnion (s := univ) (t := child)
      (fun p _ q _ hpq => h₂ p q hpq)
    rw [← e]
    exact le_trans (card_le_univ _) hcap
  intro p
  by_contra hn
  have hl : (∑ _ : P, (7:ℕ)) < ∑ i, (child i).card :=
    sum_lt_sum (fun i _ => h₁ i) ⟨p, mem_univ _, lt_of_le_of_ne (h₁ p) (Ne.symm hn)⟩
  simp only [sum_const,card_univ,smul_eq_mul] at hl
  rw [Nat.mul_comm] at hl
  omega

theorem no_shared_children {P L Q : Type} (child : P → Finset L) (parent : P → Q)
    (tag : L → Q) (hp : Function.Injective parent)
    (recovers : ∀ p, ∀ t ∈ child p, tag t = parent p) :
    ∀ p q : P, p ≠ q → Disjoint (child p) (child q) := by
  intro p q h
  apply disjoint_left.mpr
  intro u hu hv
  exact h (hp ((recovers p u hu).symm.trans (recovers q u hv)))

theorem all_cuts_add {n : ℕ} (score : ℕ → ℝ) (cost gain : ℕ → ℝ)
    (h₀ : score 0 = 0) (h : ∀ i < n, score (i+1) ≤ score i + gain i - cost i) :
    score n ≤ (∑ i ∈ range n, gain i) - ∑ i ∈ range n, cost i := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)]

end Near

