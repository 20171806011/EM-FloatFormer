import CarryImplement
import CarryGrid

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {L E X R O M D A J : Type}
variable [Fintype X] [Fintype R] [Fintype M] [Fintype J] [Fintype A]

/-- For this particular plant, costs of a common downstream action
cancel and fresh decoding has nonnegative overhead. There is always a
live path that starts at a most expensive old row. It cannot repay debt. -/
theorem funded_nonneg {P : Plant L E X R O M D A J} {π : L → Channel R A}
    {T : Task L E X A} {b : D → ℝ} (p : Approved P) (g : Funded P π T b) :
    ∀ d, 0 ≤ b d := by
  induction T generalizing b with
  | done _ => exact g
  | call l e k ih =>
    intro d
    let S := P.site l
    let R0 := univ.filter fun z => 0 < (S.law e).p z
    obtain ⟨z,v⟩ := positive_member (S.law e)
    obtain ⟨⟨x,r⟩,a,t⟩ := exists_max_image R0 (fun z => S.old e z.1 z.2 d)
      ⟨z,mem_filter.mpr ⟨mem_univ _,v⟩⟩
    have u := (mem_filter.mp a).2
    obtain ⟨m,w⟩ := positive_member (P.writer l (S.view r))
    obtain ⟨s,y⟩ := positive_member (P.decoder l m)
    obtain ⟨act,j⟩ := positive_member (π l s)
    have h := charged (p.1 l).1 u w y
    have q := t (x,s) (mem_filter.mpr ⟨mem_univ _,h.2.2.1⟩)
    have r' := (actual_support (P.site l) (P.writer l) (P.decoder l) e x s).mpr
      ⟨r,m,u,w,y⟩
    obtain ⟨c,i,b'⟩ := g x s act r' j
    have s' := h.2.2.2 d
    change (P.site l).old e x s d ≤ (P.site l).old e x r d at q
    unfold incurred at s'
    linarith [b' d,ih x act i d,(P.site l).extra_nn ((P.site l).view r) m s d]

theorem funded_current {P : Plant L E X R O M D A J} {π : L → Channel R A}
    {l : L} {e : E} {k : X → A → Task L E X A} {b : D → ℝ} (p : Approved P)
    (g : Funded P π (.call l e k) b) {x : X} {s : R}
    (v : 0 < (repaired (P.site l) (P.writer l) (P.decoder l) e).left.p (x,s)) :
    ∀ d, P.upper l e x s d ≤ (P.site l).old e x s d + b d := by
  obtain ⟨act,j⟩ := positive_member (π l s)
  obtain ⟨c,w,h⟩ := g x s act v j
  intro d
  exact (le_add_of_nonneg_right (funded_nonneg p w d)).trans (h d)

end Carry

#print axioms Carry.funded_nonneg
#print axioms Carry.funded_current
