import Std

/-! Geometry of the fixed shifts and the moment bound for a collision. -/
namespace M2Geometry
open Lean.Grind Std

/-- At each dyadic level at least one of the two fixed translations
1/3 and 2/3 has fractional part 1/3 in units of that level's length. -/
theorem shift_phase (j : Nat) :
    ∃ b m : Nat, (b = 1 ∨ b = 2) ∧ b * 2^j = 3*m + 1 := by
  induction j with
  | zero => exact ⟨1, 0, Or.inl rfl, rfl⟩
  | succ j ih =>
    obtain ⟨b, m, hb, hm⟩ := ih
    rcases hb with h | h
    · subst b
      exact ⟨2, 4*m+1, Or.inr rfl, by rw [Nat.pow_succ]; omega⟩
    · subst b
      exact ⟨1, m, Or.inl rfl, by rw [Nat.pow_succ]; omega⟩

/-- Likewise the other fractional phase 2/3 occurs in one fixed grid. -/
theorem shift_other_phase (j : Nat) :
    ∃ b m : Nat, (b = 1 ∨ b = 2) ∧ b * 2^j = 3*m + 2 := by
  induction j with
  | zero => exact ⟨2, 0, Or.inr rfl, rfl⟩
  | succ j ih =>
    obtain ⟨b, m, hb, hm⟩ := ih
    rcases hb with h | h
    · subst b
      exact ⟨2, 4*m+2, Or.inr rfl, by rw [Nat.pow_succ]; omega⟩
    · subst b
      exact ⟨1, m, Or.inl rfl, by rw [Nat.pow_succ]; omega⟩

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- m is the left boundary of the unshifted cell in units where its
length is six. The three fixed grids have boundaries m, m-2 and m+2;
a closed ball of radius less than two fits in a half-open cell.
In particular length greater than four times the radius suffices. -/
theorem adjacent_grid (m x rad : R) (hx : m ≤ x) (hx' : x < m+6) (hr : rad < 2) :
    ∃ a : R, (a = m ∨ a = m-2 ∨ a = m+2) ∧
      a ≤ x-rad ∧ x+rad < a+6 := by
  by_cases nearLeft : x < m+2
  · exact ⟨m-2, Or.inr (Or.inl rfl), by grind, by grind⟩
  by_cases nearRight : x < m+4
  · exact ⟨m, Or.inl rfl, by grind, by grind⟩
  · exact ⟨m+2, Or.inr (Or.inr rfl), by grind, by grind⟩

/-- Straight-line envelope used to absorb the linear moment after
dividing the coarse collision inequality by its cubic coefficient. -/
theorem absorb_linear (K x : R) (hK : 1 ≤ K) (hx : 0 ≤ x) :
    2*K*x ≤ x^3+4*K^2 := by
  by_cases small : x ≤ 2*K
  · have h := OrderedRing.mul_nonneg (show 0 ≤ K by grind) (show 0 ≤ 2*K-x by grind)
    have c := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := x)) hx
    grind
  · have h₀ := OrderedRing.mul_nonneg (show 0 ≤ x-1 by grind) hx
    have h₁ := OrderedRing.mul_nonneg (show 0 ≤ x^2-2*K by grind) hx
    have h₂ := OrderedRing.sq_nonneg (a := K)
    grind

/-- Here V,U are the cubic and linear moments over a radial interval
of length D, and b is its monotone profile at D/2. The third premise
is the integral of absorb_linear, the last is the tail lower bound.
This estimate makes the moderate-density cutoff independent of r. -/
theorem coarse_tail (K D E V U b : R) (h : V ≤ K*U+E)
    (hl : 2*K*U ≤ V+4*K^2*D) (ht : D*b^3 ≤ 2*V) :
    D*b^3 ≤ 8*K^2*D+4*E := by grind

#print axioms shift_phase
#print axioms shift_other_phase
#print axioms adjacent_grid
#print axioms absorb_linear
#print axioms coarse_tail
end M2Geometry
