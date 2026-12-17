import TwoSocket

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section BladeRadii

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def ballPrice (online : Bool) (W : List I → Facing J) (M : Type) (E : ℝ) :=
  ∃ (f : List I → M) (x : M → Plane J),writes online f ∧
    ∀ w,9*‖(W w).v-x (f w)‖^2≤E

def fourEnds (x : K → Plane J) (j : M → Bool → K) (r : K → Bool) (R : ℝ) :
    BallTables J M K (Bool × Bool) where
  slot q := centerSocket (r q) (x q)
  pick := j
  last q y := (r q,y)
  book l := (l.1,l.2,√(16+9*R^2))

theorem four_at {x : K → Plane J} {j : M → Bool → K} {r : K → Bool} {R : ℝ}
    {m : M} (hr : ∀ u,r (j m u)=u) (hx : ∀ u,‖x (j m u)‖=R) :
    ballWired (fourEnds x j r R) m := by
  intro u
  simp [laneSlot,fourEnds,centerSocket,hr u,hx u]

theorem four_cost (t : Facing J) (x : K → Plane J) (j : M → Bool → K)
    (r : K → Bool) (R : ℝ) (m : M) :
    ballBill t (fourEnds x j r R) m=fair (fun u => 9*‖t.v-x (j m u)‖^2) := by
  simp only [ballBill,laneSlot,fourEnds,center_exact]

theorem ball_required {online : Bool} {W : List I → Facing J} {E : ℝ}
    (h : bladeFits online W M K L E) : ballPrice online W M E := by
  obtain ⟨f,D,hf,hd⟩ := h
  exact ⟨f,fun m => rowBall (vectorRow D m),hf,fun w => (row_lower _ _).trans (hd w)⟩

theorem ball_suffices {online : Bool} {W : List I → Facing J} {E : ℝ}
    (h : ballPrice online W M E) :
    bladeFits online W M (M × Bool) (Bool × Bool) E := by
  obtain ⟨f,x,hf,hx⟩ := h
  let j : M → Bool → M × Bool := Prod.mk
  let u (q : M × Bool) := commonNorm E • (spherical (W []) (x q.1)).v
  have hs (q : M × Bool) : ‖u q‖=commonNorm E := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,Facing.norm,mul_one,abs_of_nonneg]
    exact sqrt_nonneg _
  apply deploy_balls
  refine ⟨f,fourEnds u j Prod.snd (commonNorm E),hf,fun w =>
    ⟨four_at (fun _ => rfl) (fun _ => hs _),?_⟩⟩
  rw [four_cost]
  exact fair_le fun _ => common_norm_cost _ (W []) _ (hx w)

theorem four_endpoint_equivalence (online : Bool) (W : List I → Facing J)
    (M : Type) (E : ℝ) :
    bladeFits online W M (M × Bool) (Bool × Bool) E ↔ ballPrice online W M E :=
  ⟨ball_required,ball_suffices⟩

theorem four_needed [Fintype L] {online : Bool} {W : List I → Facing J} {E : ℝ}
    (hE : E≤1/4) (h : bladeFits online W M K L E) :
    4≤Fintype.card L := by
  obtain ⟨f,B,_,hw⟩ := (exact_vector_budgets _ _ _ _ _ hE).mp h
  let g (u : Bool × Bool) := B.last (B.pick (f []) u.1) u.2
  let back (l : L) := ((B.book l).1,(B.book l).2.1)
  have he : Function.LeftInverse back g := by
    intro u
    unfold back g
    rw [((hw []).1 u.1).2]
  simpa using Fintype.card_le_of_injective g he.injective

end BladeRadii

end Feedback

#print axioms Feedback.four_at
#print axioms Feedback.four_cost
#print axioms Feedback.ball_required
#print axioms Feedback.ball_suffices
#print axioms Feedback.four_endpoint_equivalence
#print axioms Feedback.four_needed
