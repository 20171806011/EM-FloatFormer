import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace QueryFrontier
open Finset
variable {J : Type} [Fintype J]

def feasible (g n : J → ℝ) (b c : ℝ) : Prop :=
  ∃ x y : J → ℝ,
    (∀ j, 0 ≤ x j ∧ x j ≤ n j) ∧ (∀ j, 0 ≤ y j) ∧
    (∑ j, x j) ≤ b ∧ (∑ j, y j) ≤ c ∧ ∀ j, g j ≤ x j + y j

theorem min_overflow (g n : ℝ) : min g n + max 0 (g-n) = g := by
  by_cases h : g ≤ n
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
  · have h' := le_of_not_ge h
    rw [min_eq_right h',max_eq_right (sub_nonneg.mpr h')]
    linarith

theorem overflow_bound (g n x y : ℝ)
    (hx : x ≤ n) (hy : 0 ≤ y) (hg : g ≤ x + y) :
    max 0 (g-n) ≤ y := by
  exact max_le hy (by linarith)

theorem gain_polytope (g n : J → ℝ) (b c : ℝ)
    (hn : ∀ j, 0 ≤ n j) (hg : ∀ j, 0 ≤ g j) (hb : 0 ≤ b) :
    feasible g n b c ↔
      (∑ j, g j) ≤ b+c ∧ (∑ j, max 0 (g j-n j)) ≤ c := by
  constructor
  · rintro ⟨x,y,hx,hy,hb',hc',h⟩
    have hs := sum_le_sum (s := univ) (fun j _ => h j)
    rw [sum_add_distrib] at hs
    exact ⟨by linarith, (sum_le_sum (fun j _ => overflow_bound _ _ _ _ (hx j).2 (hy j) (h j))).trans hc'⟩
  · rintro ⟨hst,hov⟩
    let m := fun j => min (g j) (n j)
    let total := ∑ j, g j
    let s := ∑ j, m j
    let req := max 0 (total-c)
    have hsz : 0 ≤ s := sum_nonneg (fun j _ => le_min (hg j) (hn j))
    have hdiff : s + (∑ j, max 0 (g j-n j)) = total := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun j _ => min_overflow (g j) (n j))
    have hrb : req ≤ b := max_le hb (by simpa only [total,sub_le_iff_le_add] using hst)
    have hrs : req ≤ s := max_le hsz (by linarith only [hdiff,hov])
    let q := if s = 0 then 0 else req/s
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      split
      · rfl
      · exact div_nonneg (le_max_left _ _) hsz
    have hq1 : q ≤ 1 := by
      dsimp only [q]
      split
      · norm_num
      · exact (div_le_one (lt_of_le_of_ne hsz (Ne.symm ‹s ≠ 0›))).mpr hrs
    have hmass : q * s = req := by
      dsimp only [q]
      split
      · next he =>
        rw [zero_mul]
        have hz : req ≤ 0 := hrs.trans_eq he
        exact (hz.antisymm (le_max_left _ _)).symm
      · exact div_mul_cancel₀ _ ‹s ≠ 0›
    let x := fun j => q * m j
    let y := fun j => g j - x j
    have hmn : ∀ j, 0 ≤ m j := fun j => le_min (hg j) (hn j)
    have hxlo : ∀ j, 0 ≤ x j := fun j => mul_nonneg hq0 (hmn j)
    have hxhi : ∀ j, x j ≤ m j := fun j => by
      change q * m j ≤ m j
      simpa using mul_le_mul_of_nonneg_right hq1 (hmn j)
    have sumx : (∑ j, x j) = req := by rw [show (∑ j, x j) = q*s by simp only [x,s,mul_sum],hmass]
    refine ⟨x,y,fun j => ⟨hxlo j,(hxhi j).trans (min_le_right _ _)⟩,
       fun j => sub_nonneg.mpr ((hxhi j).trans (min_le_left _ _)),sumx.le.trans hrb,?_,?_⟩
    · change (∑ j, (g j-x j)) ≤ c
      rw [sum_sub_distrib,sumx]
      exact sub_le_comm.mp (le_max_right 0 (total-c))
    · intro j
      dsimp only [y]
      linarith

theorem cap_sum (g n x y : J → ℝ)
    (hx : (∑ j, x j) ≤ (∑ j, n j)) (hy : (∑ j, y j) ≤ 0)
    (h : ∀ j, g j ≤ x j + y j)
    (hcap : (∑ j, n j) ≤ ∑ j, g j) :
    ∀ j, g j = x j + y j := by
  have hs := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_add_distrib] at hs
  have he : (∑ j, (x j+y j)) = ∑ j, g j := by
    rw [sum_add_distrib]
    linarith
  intro j
  by_contra hn
  have hh : 0 < x j+y j-g j := sub_pos.mpr ((h j).lt_of_ne hn)
  have hp : 0 < ∑ j, (x j+y j-g j) :=
    sum_pos' (fun k _ => sub_nonneg.mpr (h k)) ⟨j,mem_univ _,hh⟩
  rw [sum_sub_distrib,he,sub_self] at hp
  exact (lt_irrefl _) hp

theorem gains_collapse (b c g i u v t : ℝ)
    (h0 : g ≤ i) (h1 : i ≤ u) (h2 : u ≤ v)
    (h3 : v ≤ t) (h4 : t ≤ b+c) (eq : g = b+c) :
    i = b+c ∧ u = b+c ∧ v = b+c ∧ t = b+c := by
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end QueryFrontier

