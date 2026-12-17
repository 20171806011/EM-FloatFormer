import Std

namespace HiddenPartition

/-- If on a common erasure event both code designs fill every message for
every fixed survivor value, a common world-blind decoder forces them to
be the same encoding. The paper establishes fibre exhaustion at q bits. -/
theorem saturated_common_decoder {X Side M : Type}
    (E₀ E₁ : X → M) (side : X → Side) (D : M → Side → X)
    (ok₀ : ∀ x, D (E₀ x) (side x) = x)
    (ok₁ : ∀ x, D (E₁ x) (side x) = x)
    (covers₁ : ∀ m x, ∃ y, side y = side x ∧ E₁ y = m) :
    E₀ = E₁ := by
  funext x
  obtain ⟨y, hside, hmsg⟩ := covers₁ (E₀ x) x
  have a := ok₁ y
  rw [hside, hmsg, ok₀] at a
  rw [← a] at hmsg
  exact hmsg.symm

/-- The screening coupling modifies only the tested group's choice. -/
def alter {G X : Type} [DecidableEq G] (f : G → X) (g : G) (u : X) : G → X :=
  fun i => if i = g then u else f i

theorem any_screen_change_at_tested_group {G X : Type} [DecidableEq G]
    (f : G → X) (g i : G) (u : X) (h : alter f g u i ≠ f i) : i = g := by
  by_cases a : i = g
  · exact a
  · exact False.elim (h (by simp [alter,a]))

#print axioms saturated_common_decoder
#print axioms any_screen_change_at_tested_group
end HiddenPartition

