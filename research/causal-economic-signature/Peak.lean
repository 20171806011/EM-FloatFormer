import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
noncomputable section
namespace Recovery

variable {A : Type} [Fintype A]

def pick (u : A → ℝ) : Option A → ℝ
  | none => 0
  | some a => u a

def best (u : A → ℝ) := Finset.univ.sup' Finset.univ_nonempty (pick u)

theorem picked (u : A → ℝ) (a : Option A) : pick u a ≤ best u :=
  Finset.le_sup' (pick u) (Finset.mem_univ _)

theorem rest (u : A → ℝ) : 0 ≤ best u := picked u none
theorem offer (u : A → ℝ) (a : A) : u a ≤ best u := picked u (some a)

theorem best_le {u : A → ℝ} {x : ℝ} (p : 0 ≤ x) (q : ∀ a, u a ≤ x) : best u ≤ x := by
  apply Finset.sup'_le
  rintro (_|a) _
  · exact p
  exact q a

theorem maximizer (u : A → ℝ) : ∃ a, pick u a=best u := by
  obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (pick u)
  exact ⟨a,e.symm⟩

theorem best_mono {u v : A → ℝ} (g : ∀ a, u a ≤ v a) : best u ≤ best v :=
  best_le (rest v) (fun a => (g a).trans (offer v a))

theorem best_clamp (u : A → ℝ) : best (fun a => max 0 (u a))=best u :=
  le_antisymm (best_le (rest u) (fun a => max_le (rest u) (offer u a)))
    (best_mono (fun _ => le_max_right _ _))

theorem best_shift (u : A → ℝ) {t : ℝ} (p : 0 ≤ t) :
    best (fun a => u a-t)=max 0 (best u-t) := by
  apply le_antisymm
  · exact best_le (le_max_left _ _) (fun a =>
      le_trans (sub_le_sub_right (offer u a) t) (le_max_right _ _))
  refine max_le (rest _) ?_
  rw [sub_le_iff_le_add]
  exact best_le (add_nonneg (rest _) p) (fun a => sub_le_iff_le_add.mp
    (offer (fun i => u i-t) a))

theorem clip_pos {x : ℝ} (h : 0 < max 0 x) : 0 < x :=
  (lt_max_iff.mp h).resolve_left (lt_irrefl _)

theorem clip_sub (x : ℝ) {t : ℝ} (p : 0 ≤ t) :
    max 0 (max 0 x - t) = max 0 (x-t) := by
  rcases le_total 0 x with q|q
  · rw [max_eq_right q]
  rw [max_eq_left q,max_eq_left (show 0-t ≤ 0 by linarith),
    max_eq_left (show x-t ≤ 0 by linarith)]

end Recovery

#print axioms Recovery.picked
#print axioms Recovery.rest
#print axioms Recovery.offer
#print axioms Recovery.best_le
#print axioms Recovery.maximizer
#print axioms Recovery.best_mono
#print axioms Recovery.best_clamp
#print axioms Recovery.best_shift
#print axioms Recovery.clip_pos
#print axioms Recovery.clip_sub
