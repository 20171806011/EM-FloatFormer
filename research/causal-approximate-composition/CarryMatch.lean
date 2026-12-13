import CarryMachine

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {X J : Type} [Fintype X] [Fintype J] {t : Plan J}

theorem realize_tree (g : tiled X t) (w : Play J) (h : Valid Eq t w) :
    ∃ T : Machine X J, template T = w := by
  induction t generalizing w with
  | stop =>
    cases w with
    | stop s => exact ⟨.finish s,rfl⟩
    | see => exact False.elim h
  | take B t ih =>
    cases w with
    | stop => exact False.elim h
    | see A k =>
      change A = B ∧ ∀ j, Valid Eq t (k j) at h
      obtain ⟨rfl,h⟩ := h
      obtain ⟨⟨G⟩,u⟩ := g
      choose f e using fun j => ih u _ (h j)
      exact ⟨.ask A G f,congrArg (Play.see A) (funext e)⟩
  | fork l r i j =>
    rcases h with h|h
    · exact i g.1 w h
    · exact j g.2 w h

theorem machine_sound {T : Machine X J} (r : Ready t) (h : Valid Certified t (template T)) :
    sound T := by
  induction t generalizing T with
  | stop => cases T; exact trivial; exact False.elim h
  | take B t ih =>
    cases T with
    | finish => exact False.elim h
    | ask A G k =>
      change Certified A B ∧ ∀ j, Valid Certified t (template (k j)) at h
      obtain ⟨g,h⟩ := h
      exact ⟨g.1,fun j => ih r.2 (h j)⟩
  | fork l q i j =>
    rcases h with h|h
    · exact i r.1 h
    · exact j r.2 h

theorem realized_valid {T : Machine X J} (r : Ready t) (h : Valid Certified t (template T))
    (π : Policy T) : Valid Certified t (use T π) := by
  induction t generalizing T with
  | stop => cases T; exact h; exact False.elim h
  | take B t ih =>
    cases T with
    | finish => exact False.elim h
    | ask A G k =>
      change Certified A B ∧ ∀ j, Valid Certified t (template (k j)) at h
      obtain ⟨g,h⟩ := h
      exact ⟨compile_after g (through G π.1),fun j => ih r.2 (h j) (π.2 j)⟩
  | fork l q i j =>
    rcases h with h|h
    · exact Or.inl (i r.1 h π)
    · exact Or.inr (j r.2 h π)

theorem realized_bound {T : Machine X J} (r : Ready t) (h : Valid Certified t (template T))
    (π σ : Policy T) (a : allowed T π) (b : allowed T σ) (e : forgets T σ)
    {u v : ℝ} (nu : 0 ≤ u) (nv : 0 ≤ v) :
    u * pay T σ - v * pay T π ≤ limit t u v := by
  have s := machine_sound r h
  rw [forced_pay s σ b e,← compiled_left s π a]
  exact plan_bound r (realized_valid r h π) nu nv

/-- Optimal, not tied to mimicking a particular reference policy. -/
def Optimal (T : Machine X J) (π : Policy T) : Prop :=
  allowed T π ∧ ∀ τ, allowed T τ → pay T π ≤ pay T τ

def OneOptimal (T : Machine X J) (π : Policy T) : Prop :=
  allowed T π ∧ forgets T π ∧ ∀ τ, allowed T τ → forgets T τ → pay T π ≤ pay T τ

theorem all_blind_optimal {T : Machine X J} (s : sound T) (π : Policy T)
    (a : allowed T π) (b : forgets T π) : OneOptimal T π := by
  refine ⟨a,b,fun τ c d => ?_⟩
  rw [forced_pay s π a b,forced_pay s τ c d]

theorem realized_sharp (r : Ready t) (g : tiled X t)
    {u v : ℝ} (nu : 0 ≤ u) (nv : 0 < v) :
    ∃ T : Machine X J, Valid Eq t (template T) ∧ Optimal T (copy T) ∧
      OneOptimal T (refill T) ∧ u*pay T (refill T) - v*pay T (copy T) = limit t u v := by
  obtain ⟨w,h,e⟩ := attain t u v
  obtain ⟨T,rfl⟩ := realize_tree g w h
  have s := machine_sound r (identity_certified r h)
  obtain ⟨a,k⟩ := copy_works T
  obtain ⟨b,c⟩ := refill_works T
  have d : u*pay T (refill T) - v*pay T (copy T) = limit t u v := by
    rw [forced_pay s _ b c,pay,k]
    exact e
  refine ⟨T,h,⟨a,?_⟩,all_blind_optimal s _ b c,d⟩
  intro π p
  have q := realized_bound r (identity_certified r h) π (refill T) p b c nu nv.le
  rw [← d] at q
  exact le_of_mul_le_mul_left (by linarith : v*pay T (copy T) ≤ v*pay T π) nv

/-- Smallest valid constant, witnessed by a concrete one-name erasure
and two true optima on the very same machine. -/
theorem matching (r : Ready t) (g : tiled X t) (c : ℝ) :
    (∀ T : Machine X J, Valid Eq t (template T) →
      ∀ π σ : Policy T, Optimal T π → OneOptimal T σ → pay T σ - pay T π ≤ c) ↔
      limit t 1 1 ≤ c := by
  constructor
  · intro k
    obtain ⟨T,h,a,b,d⟩ := realized_sharp r g zero_le_one zero_lt_one
    rw [← d,one_mul,one_mul]
    exact k T h _ _ a b
  · intro k T h π σ a b
    have q := realized_bound r (identity_certified r h) π σ a.1 b.1 b.2.1 zero_le_one zero_le_one
    simpa only [one_mul] using q.trans k

end Carry

#print axioms Carry.realize_tree
#print axioms Carry.machine_sound
#print axioms Carry.realized_valid
#print axioms Carry.realized_bound
#print axioms Carry.all_blind_optimal
#print axioms Carry.realized_sharp
#print axioms Carry.matching
