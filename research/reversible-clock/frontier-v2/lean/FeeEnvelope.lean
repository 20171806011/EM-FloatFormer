import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
At fixed deadline and memory capacity, let B(k) be the best base energy of a
feasible path with exactly k erasures, after optimizing operation durations.
A(k) excludes infeasible counts. The additional per-erasure price L is uniform
and additive. Erasure duration, kinetics, and retention belong in B(k).
-/
namespace Erasure

def cost (B : Nat → ℝ) (L : ℝ) (k : Nat) := B k + (k:ℝ)*L

def wins (A : Nat → Prop) (B : Nat → ℝ) (L : ℝ) (k : Nat) : Prop :=
  A k ∧ ∀ j, A j → cost B L k ≤ cost B L j

/-- The winning prices for a specified count are the intersection of two
families of closed half-lines. This includes ties and infeasible strata. -/
theorem winning_interval (A : Nat → Prop) (B : Nat → ℝ) (L : ℝ) (k : Nat) :
    wins A B L k ↔ A k ∧
      (∀ j < k, A j → L ≤ (B j - B k) / ((k:ℝ)-(j:ℝ))) ∧
      (∀ j > k, A j → (B k - B j) / ((j:ℝ)-(k:ℝ)) ≤ L) := by
  constructor
  · rintro ⟨hak, h⟩
    refine ⟨hak, ?_, ?_⟩
    · intro j hj haj
      have hp : 0 < (k:ℝ)-(j:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
      have he := h j haj
      unfold cost at he
      apply (le_div_iff₀ hp).2
      linarith
    · intro j hj haj
      have hp : 0 < (j:ℝ)-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
      have he := h j haj
      unfold cost at he
      apply (div_le_iff₀ hp).2
      linarith
  · rintro ⟨hak, below, above⟩
    refine ⟨hak, ?_⟩
    intro j haj
    rcases lt_trichotomy j k with hj | rfl | hj
    · have hp : 0 < (k:ℝ)-(j:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
      have he := (le_div_iff₀ hp).1 (below j hj haj)
      unfold cost
      linarith
    · exact le_rfl
    · have hp : 0 < (j:ℝ)-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
      have he := (div_le_iff₀ hp).1 (above j hj haj)
      unfold cost
      linarith

/-- Every optimum at the higher price uses at most as many erasures as every
optimum at the lower price. No rule for breaking ties is required. -/
theorem count_antitone {A : Nat → Prop} {B : Nat → ℝ} {L₁ L₂ : ℝ} {i j : Nat}
    (hp : L₁ < L₂) (h₁ : wins A B L₁ i) (h₂ : wins A B L₂ j) : j ≤ i := by
  by_contra! hij
  have hc : (0:ℝ) < (j:ℝ)-(i:ℝ) := sub_pos.mpr (by exact_mod_cast hij)
  have h₃ := mul_pos hc (sub_pos.mpr hp)
  have h₄ := h₁.2 j h₂.1
  have h₅ := h₂.2 i h₁.1
  unfold cost at h₄ h₅
  linarith

/-- Zero erasures is optimal precisely above every feasible break-even price.
With finitely many nonzero tiers, their maximum is the sharp threshold. -/
theorem zero_optimal (A : Nat → Prop) (B : Nat → ℝ) (L : ℝ) :
    wins A B L 0 ↔ A 0 ∧ ∀ j > 0, A j → (B 0 - B j) / (j:ℝ) ≤ L := by
  simpa using winning_interval A B L 0

/-- A purely algebraic nondominated tier can be unsupported. These base
energies model three feasible tiers; this is an envelope witness, independent
of any particular pebbling instance. -/
def exampleBase (k : Nat) : ℝ := if k = 0 then 5 else if k = 1 then 4 else 0

theorem unsupported_middle (L : ℝ) : ¬ wins (fun k => k ≤ 2) exampleBase L 1 := by
  intro h
  have lo := h.2 0 (by decide)
  have hi := h.2 2 (by decide)
  norm_num [cost, exampleBase] at lo hi
  linarith

#print axioms winning_interval
#print axioms count_antitone
#print axioms zero_optimal
#print axioms unsupported_middle

end Erasure
