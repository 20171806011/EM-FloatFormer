import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace LateMenu

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type*}

theorem endpointsSplit {p e : K} (he : e < 1)
    (h₁ : |1-p| ≤ e) (h₂ : |(-1)-p| ≤ e) : False := by
  rw [abs_le] at *
  linarith [h₁.2,h₂.1]

theorem lowerFromPositive {p e x : K}
    (h₁ : |1-p| ≤ e) (h₂ : |x-p| ≤ e) : 1-2*e ≤ x := by
  rw [abs_le] at *
  linarith [h₁.2,h₂.1]

theorem upperFromNegative {p e x : K}
    (h₁ : |(-1)-p| ≤ e) (h₂ : |x-p| ≤ e) : x ≤ 2*e-1 := by
  rw [abs_le] at *
  linarith [h₁.1,h₂.2]

theorem positiveAnchoredBox {x t : K} (hlo : -t ≤ x) (hhi : x ≤ 1) :
    |x-(1-t)/2| ≤ (1+t)/2 := by
  rw [abs_le]; constructor <;> linarith

theorem negativeAnchoredBox {x t : K} (hlo : -1 ≤ x) (hhi : x ≤ t) :
    |x-(t-1)/2| ≤ (1+t)/2 := by
  rw [abs_le]; constructor <;> linarith

omit [IsStrictOrderedRing K] in
theorem pairCoverIff (p : I → K) (t : K) :
    ((∀ i, -t ≤ p i) ∨ (∀ j, p j ≤ t)) ↔
    ∀ i j, -t ≤ p i ∨ p j ≤ t := by
  classical
  constructor
  · intro h i j
    rcases h with l|r
    · exact Or.inl (l i)
    · exact Or.inr (r j)
  · intro h
    by_cases l : ∀ i, -t ≤ p i
    · exact Or.inl l
    · push Not at l
      obtain ⟨i,hi⟩ := l
      exact Or.inr (fun j => (h i j).resolve_left (not_le_of_gt hi))

theorem allPairsSuffice (p : I → K) (t : K)
    (h : ∀ i j, p j-p i ≤ 2*t) :
    (∀ i, -t ≤ p i) ∨ (∀ j, p j ≤ t) := by
  rw [pairCoverIff]
  intro i j
  by_cases h' : -t ≤ p i
  · exact Or.inl h'
  · exact Or.inr (by linarith [h i j])

theorem contrastNecessary (p : I → K) (i j : I) (t r : K)
    (hm : (∀ i, -t ≤ p i) ∨ (∀ j, p j ≤ t))
    (hi : p i = -r) (hj : p j = r) : r ≤ t := by
  rcases hm with h|h
  · linarith [h i]
  · linarith [h j]

theorem unitChord {a b c d : K} (h₁ : a*a+b*b=1) (h₂ : c*c+d*d=1) :
    (a-c)^2+(b-d)^2=2*(1-(a*c+b*d)) := by nlinarith

theorem projectionSquare (x y a b : K) :
    (x*a+y*b)^2 ≤ (x*x+y*y)*(a*a+b*b) := by
  nlinarith [sq_nonneg (x*b-y*a)]

-- If the length of the oriented chord is 2r, its unit direction attains
-- projections +r and -r. The zero-chord case is handled separately.
theorem witnessProjections {a b c d r : K}
    (h₁ : a*a+b*b=1) (h₂ : c*c+d*d=1)
    (hd : (a-c)^2+(b-d)^2=4*r^2) (hr : 0 < r) :
    (((a-c)/(2*r))^2+((b-d)/(2*r))^2=1) ∧
    (((a-c)/(2*r))*a+((b-d)/(2*r))*b=r) ∧
    (((a-c)/(2*r))*c+((b-d)/(2*r))*d= -r) := by
  have hne : r ≠ 0 := ne_of_gt hr
  constructor
  · field_simp
    nlinarith
  constructor <;> field_simp <;> nlinarith

-- 'n' here counts distinct projective directions. Lift the closing endpoint
-- of a sorted half-turn to the opposite color of the initial endpoint.
theorem adjacentChange {C : Type*} (color : ℕ → C) (n : ℕ)
    (h : color 0 ≠ color n) : ∃ i < n, color i ≠ color (i+1) := by
  classical
  by_contra ht
  push Not at ht
  have hi : ∀ j ≤ n, color 0 = color j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (ht j (by omega))
  exact h (hi n (by omega))

theorem signedDiameterLower {C : Type*} (color : ℕ → C) (n : ℕ)
    (gap : ℕ → K) (H g D : K) (antipodal : color 0 ≠ color n)
    (bound : ∀ j < n, gap j ≤ g)
    (flip : ∀ j < n, color j ≠ color (j+1) → H-gap j ≤ D) :
    H-g ≤ D := by
  obtain ⟨j,hn,hj⟩:=adjacentChange color n antipodal
  linarith [bound j hn, flip j hn hj]

theorem cutWidthUpper {a b lo H g : K}
    (ha : lo ≤ a) (ha' : a ≤ lo+H-g)
    (hb : lo ≤ b) (hb' : b ≤ lo+H-g) : |a-b| ≤ H-g := by
  rw [abs_le]; constructor <;> linarith

end LateMenu
#print axioms LateMenu.endpointsSplit
#print axioms LateMenu.lowerFromPositive
#print axioms LateMenu.upperFromNegative
#print axioms LateMenu.positiveAnchoredBox
#print axioms LateMenu.negativeAnchoredBox
#print axioms LateMenu.pairCoverIff
#print axioms LateMenu.allPairsSuffice
#print axioms LateMenu.contrastNecessary
#print axioms LateMenu.unitChord
#print axioms LateMenu.projectionSquare
#print axioms LateMenu.witnessProjections
#print axioms LateMenu.adjacentChange
#print axioms LateMenu.signedDiameterLower
#print axioms LateMenu.cutWidthUpper
