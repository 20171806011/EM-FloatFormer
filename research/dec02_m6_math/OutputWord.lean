import Std

/-! A global scalar output alphabet for the uniform endpoint. All costs below
are twelve times the integrated squared error. The polynomial endpoint
difference is explicit. No measure, probability law, or integration rule is
assumed as a Lean axiom. The transfer from the integral to the antiderivative
and from a real codebook to its clipped Voronoi intervals is given in prose. -/

namespace M6.OutputWord

open Lean.Grind
attribute [local instance] Semiring.natCast

structure Cell (F : Type) where
  left : F
  width : F
  output : F

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Endpoint difference of four times the cubed residual. -/
def cost12 (c : Cell F) : F :=
  4 * ((c.left + c.width - c.output)^3 - (c.left - c.output)^3)

def totalWidth (cells : List (Cell F)) : F := (cells.map Cell.width).sum
def totalCost12 (cells : List (Cell F)) : F := (cells.map cost12).sum

/-- Pairwise Voronoi comparison, including ties and duplicate codewords. -/
theorem nearest_le_left (x a b : F) (hab : a ≤ b) (hx : 2*x ≤ a+b) :
    (x-a)^2 ≤ (x-b)^2 := by
  have h₁ : 0 ≤ b-a := by grind
  have h₂ : 0 ≤ a+b-2*x := by grind
  have := OrderedRing.mul_nonneg h₁ h₂
  grind

theorem nearest_le_right (x a b : F) (hab : a ≤ b) (hx : a+b ≤ 2*x) :
    (x-b)^2 ≤ (x-a)^2 := by
  have h₁ : 0 ≤ b-a := by grind
  have h₂ : 0 ≤ 2*x-a-b := by grind
  have := OrderedRing.mul_nonneg h₁ h₂
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- A cell's midpoint is optimal for arbitrary reproduction values. -/
theorem interval_cost_identity (c : Cell F) :
    cost12 c = c.width^3 + 3*c.width*(2*c.left+c.width-2*c.output)^2 := by
  unfold cost12
  grind

/-- The tangent remainder factors as a nonnegative square times a width. -/
theorem cube_tangent (u m : F) (hu : 0 ≤ u) (hm : 0 ≤ m) :
    3*m^2*u - 2*m^3 ≤ u^3 := by
  have h₁ := OrderedRing.sq_nonneg (a := u-m)
  have h₂ : 0 ≤ u + 2*m := by grind
  have := OrderedRing.mul_nonneg h₁ h₂
  grind

/-- Valid for unequal widths, zero-width intervals and non-midpoint outputs. -/
theorem cell_tangent (c : Cell F) (m : F) (hu : 0 ≤ c.width) (hm : 0 ≤ m) :
    3*m^2*c.width - 2*m^3 ≤ cost12 c := by
  have h₁ := OrderedRing.sq_nonneg (a := 2*c.left+c.width-2*c.output)
  have h₂ := OrderedRing.mul_nonneg hu h₁
  have h₃ := cube_tangent c.width m hu hm
  rw [interval_cost_identity]
  grind

theorem sum_tangent (cells : List (Cell F)) (m : F) (hm : 0 ≤ m)
    (hw : ∀ c ∈ cells, 0 ≤ c.width) :
    3*m^2*totalWidth cells - 2*(cells.length : F)*m^3 ≤ totalCost12 cells := by
  induction cells with
  | nil =>
      simp [totalWidth, totalCost12, Semiring.natCast_zero]
      grind
  | cons c cs ih =>
      have h₁ := cell_tangent c m (hw c (by simp)) hm
      have h₂ := ih (fun d hd => hw d (by simp [hd]))
      change 3*m^2*(c.width + totalWidth cs) - 2*((cs.length+1 : Nat) : F)*m^3 ≤
        cost12 c + totalCost12 cs
      rw [Semiring.natCast_succ]
      grind

/-- Unit-length partition, with m = 1 / number of cells. Empty Voronoi
cells can be retained for unused reconstruction symbols. -/
theorem partition_lower (cells : List (Cell F)) (m : F) (hm : 0 ≤ m)
    (hw : ∀ c ∈ cells, 0 ≤ c.width) (hunit : totalWidth cells = 1)
    (hcount : (cells.length : F)*m = 1) :
    m^2 ≤ totalCost12 cells := by
  have h := sum_tangent cells m hm hw
  rw [hunit] at h
  have he : 3*m^2*1 - 2*(cells.length : F)*m^3 = m^2 := by grind
  simpa only [he] using h

/-- Executable equal-width partition with the actual midpoints as outputs. -/
def midpointCells (n : Nat) (left m : F) : List (Cell F) :=
  match n with
  | 0 => []
  | k+1 => ⟨left,m,left+m/2⟩ :: midpointCells k (left+m) m

theorem midpoint_layout (n : Nat) (left m : F) :
    (midpointCells n left m).length = n ∧
    totalWidth (midpointCells n left m) = (n : F)*m ∧
    totalCost12 (midpointCells n left m) = (n : F)*m^3 := by
  induction n generalizing left with
  | zero =>
      simp [midpointCells, totalWidth, totalCost12, Semiring.natCast_zero]
      grind
  | succ k ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (left+m)
      refine ⟨by simp [midpointCells, h₁], ?_, ?_⟩
      · change m + totalWidth (midpointCells k (left+m) m) = (↑(k+1) : F)*m
        rw [h₂, Semiring.natCast_succ]
        grind
      · change cost12 ⟨left,m,left+m/2⟩ + totalCost12 (midpointCells k (left+m) m) =
          (↑(k+1) : F)*m^3
        rw [h₃, Semiring.natCast_succ, interval_cost_identity]
        dsimp
        grind

theorem midpoint_attains (n : Nat) (m : F) (h : (n : F)*m=1) :
    totalWidth (midpointCells n 0 m) = 1 ∧
    totalCost12 (midpointCells n 0 m) = m^2 := by
  obtain ⟨_,hw,hc⟩ := midpoint_layout n (0:F) m
  exact ⟨hw.trans h, by rw [hc]; grind⟩

#print axioms nearest_le_left
#print axioms nearest_le_right
#print axioms interval_cost_identity
#print axioms cube_tangent
#print axioms cell_tangent
#print axioms sum_tangent
#print axioms partition_lower
#print axioms midpoint_layout
#print axioms midpoint_attains

end M6.OutputWord
