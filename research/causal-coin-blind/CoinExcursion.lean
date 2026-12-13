import CoinLearn

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {δ : ℝ}

open Classical in
def crossesLevel (D : Device S) (δ : ℝ) (x : Word) :=
  decide (δ ≤ |out D x - truth x|)

/-- True mass of a threshold crossing in the subtree, including its root. -/
def hit (D : Device S) (δ : ℝ) : ℕ → Word → ℝ
  | 0, x => if crossesLevel D δ x then mix x else 0
  | n+1, x => if crossesLevel D δ x then mix x else
      hit D δ n (x++[false]) + hit D δ n (x++[true])

theorem when_crossed (x : Word) (h : crossesLevel D δ x = true) :
    δ * mix x ≤ loss D mix truth x := by
  simp only [crossesLevel,decide_eq_true_eq] at h
  rw [loss,mul_comm δ]
  exact mul_le_mul_of_nonneg_left h (mix_balance.2.1 x).le

theorem hit_le (D : Device S) (δ : ℝ) (x : Word) (n : ℕ) :
    δ * hit D δ n x ≤ stopped D (crossesLevel D δ) n x := by
  induction n generalizing x with
  | zero =>
    rw [hit,stopped]
    split
    · exact when_crossed x (by assumption)
    rw [mul_zero,loss]
    exact mul_nonneg (mix_balance.2.1 x).le (abs_nonneg _)
  | succ n ih =>
    rw [hit,stopped]
    split
    · exact when_crossed x (by assumption)
    rw [mul_add]
    exact add_le_add (ih _) (ih _)

/-- One burn-in date works for every later starting time and every finite
observation window. A crossing anywhere in that window counts. -/
theorem no_late_excursion (δ γ : ℝ) (d : 0 < δ) (g : 0 < γ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n : ℕ, nodes t (hit lesson δ n) [] < γ := by
  obtain ⟨t₀,q⟩ := learns.2.2 (δ*γ) (mul_pos d g)
  refine ⟨t₀,fun t l n => ?_⟩
  apply lt_of_mul_lt_mul_left _ d.le
  rw [← node_scale]
  exact lt_of_le_of_lt (node_order (fun x _ => hit_le lesson δ x n))
    (q t l n (crossesLevel lesson δ))

end Needle

#print axioms Needle.when_crossed
#print axioms Needle.hit_le
#print axioms Needle.no_late_excursion
