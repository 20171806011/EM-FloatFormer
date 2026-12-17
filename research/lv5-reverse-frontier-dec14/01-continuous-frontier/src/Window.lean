import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace QueryFrontier
open Finset
open scoped Classical

def endpointRank (s : Finset ℝ) (x : ℝ) : Fin (s.card + 1) :=
  ⟨(s.filter fun t => t ≤ x).card,Nat.lt_succ_of_le ((card_filter_le _ _))⟩

theorem prefix_inclusion {s : Finset ℝ} {x y : ℝ} (h : x ≤ y) :
    (s.filter fun t => t ≤ x) ⊆ (s.filter fun t => t ≤ y) := by
  intro t ht
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.trans h⟩

theorem rank_same_prefix {s : Finset ℝ} {x y : ℝ} (h : endpointRank s x = endpointRank s y) :
    (s.filter fun t => t ≤ x) = (s.filter fun t => t ≤ y) := by
  have hc := congrArg Fin.val h
  change (s.filter fun t => t ≤ x).card = (s.filter fun t => t ≤ y).card at hc
  rcases le_total x y with hxy|hyx
  · exact eq_of_subset_of_card_le (prefix_inclusion hxy) hc.symm.le
  · exact (eq_of_subset_of_card_le (prefix_inclusion hyx) hc.le).symm

theorem rank_threshold {s : Finset ℝ} {t x y : ℝ} (ht : t ∈ s)
    (h : endpointRank s x = endpointRank s y) :
    (t ≤ x ↔ t ≤ y) := by
  have ht' : (t ∈ s.filter fun a => a ≤ x) ↔ t ∈ s.filter fun a => a ≤ y := by
    rw [rank_same_prefix h]
  simpa only [mem_filter,ht,true_and] using ht'

theorem rank_window {s : Finset ℝ} {a b x y : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (h : endpointRank s x = endpointRank s y) :
    (a ≤ x ∧ x < b ↔ a ≤ y ∧ y < b) := by
  have ha' := rank_threshold ha h
  have hb' := rank_threshold hb h
  simp only [← not_le,ha',hb']

variable {J : Type} [Fintype J]
abbrev signatures (s : J → Finset ℝ) := ∀ j, Fin ((s j).card+1)

theorem signature_card (s : J → Finset ℝ) : Fintype.card (signatures s) = ∏ j, ((s j).card+1) := by
  simp [signatures]

omit [Fintype J] in
theorem shared_menu_cells (s : J → Finset ℝ) (x y : J → ℝ)
    (h : ∀ j, endpointRank (s j) (x j) = endpointRank (s j) (y j))
    {j : J} {T : Finset (ℝ × ℝ)} (hT : ∀ w ∈ T, w.1 ∈ s j ∧ w.2 ∈ s j) :
    (∃ w ∈ T, w.1 ≤ x j ∧ x j < w.2) ↔ (∃ w ∈ T, w.1 ≤ y j ∧ y j < w.2) := by
  constructor
  · rintro ⟨w,hw,ha⟩
    exact ⟨w,hw,(rank_window (hT w hw).1 (hT w hw).2 (h j)).mp ha⟩
  · rintro ⟨w,hw,ha⟩
    exact ⟨w,hw,(rank_window (hT w hw).1 (hT w hw).2 (h j)).mpr ha⟩

end QueryFrontier

