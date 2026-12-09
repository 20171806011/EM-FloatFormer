import Std

namespace DelayReceipt

/-- Center-to-center separation is blind to a common acquisition offset. -/
theorem common_clock_cancels (t₁ t₂ k : Int) :
    (t₂ + k) - (t₁ + k) = t₂ - t₁ := by omega

/-- If delay zero is not pinned, two distinct candidate paths can explain the same stamp. -/
theorem unknown_delay_origin_alias (stamp t₁ t₂ : Int) (h : t₁ ≠ t₂) :
    ∃ k₁ k₂ : Int, k₁ ≠ k₂ ∧ t₁ + k₁ = stamp ∧ t₂ + k₂ = stamp := by
  exact ⟨stamp - t₁, stamp - t₂, by omega, by omega, by omega⟩

/-- Strict band gap, after adding both uncertainty radii and an operational resolution cell. -/
theorem robust_resolution_cell (t₁ t₂ u₁ u₂ res a b : Int)
    (h : t₁ + u₁ + res < t₂ - u₂)
    (hu : a ≤ t₁ + u₁) (hl : t₂ - u₂ ≤ b) :
    res < b - a := by omega

/-- Equality at the edge of a closed uncertainty band is not strictly resolvable. -/
theorem touching_bands_at_margin (t₁ t₂ u₁ u₂ res : Int)
    (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂)
    (h : t₁ + u₁ + res = t₂ - u₂) :
    ∃ a b : Int, t₁ - u₁ ≤ a ∧ a ≤ t₁ + u₁ ∧
      t₂ - u₂ ≤ b ∧ b ≤ t₂ + u₂ ∧ b - a = res := by
  exact ⟨t₁ + u₁, t₂ - u₂, by omega, by omega, by omega, by omega, by omega⟩

#print axioms common_clock_cancels
#print axioms unknown_delay_origin_alias
#print axioms robust_resolution_cell
#print axioms touching_bands_at_margin

end DelayReceipt
