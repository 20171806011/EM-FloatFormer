import Std
namespace M3CriticalCloud
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A constant guard suffices even when the cloud width is a constant
multiple of noise. Here m is the smaller of x and the sensor width. -/
theorem coarse_localization (x m η σ : R) (hσ : 0 < σ)
    (hm : m = x ∨ m = σ) (hn : 0 ≤ m) (hη : 65536*σ ≤ η)
    (hbound : η*m ≤ 8192*(σ*σ)) : 8*x ≤ σ := by
  have ha := OrderedRing.mul_le_mul_of_nonneg_right hη hn
  apply Classical.byContradiction
  intro h
  rcases hm with he | he
  · subst m
    have h' : σ < 8*x := by grind
    have hh := OrderedRing.mul_lt_mul_of_pos_right h' hσ
    grind
  · subst m
    have hh := OrderedRing.mul_lt_mul_of_pos_right hσ hσ
    grind

/-- The witness-extension error has the same order as H=nσ/256 on the
unsaturated branch. The left hand side has been multiplied by η. -/
theorem witness_budget (η σ n err : R) (hn : 0 ≤ n) (hs : 0 ≤ σ)
    (hη : 65536*σ ≤ η) (h : η*err ≤ 512*n*(σ*σ)) :
    η*(128*err) ≤ η*(n*σ) := by
  have hns : 0 ≤ n*σ := by
    have h' := OrderedRing.mul_le_mul_of_nonneg_left hs hn
    grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hη hns
  grind

#print axioms coarse_localization
#print axioms witness_budget
end M3CriticalCloud
