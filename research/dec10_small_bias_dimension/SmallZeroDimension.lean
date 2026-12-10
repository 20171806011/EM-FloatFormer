import Std
set_option linter.unusedVariables false

/-! The unbounded-dimension full-subcube adversary. Integer coordinates
mean an arbitrary common exact scale, not a bounded exhaustive search. -/
namespace SmallZero

def exc (u e : Int) : Int := max 0 (u-e)

/-- In a quiet prefix choose the offset opposite the largest sign, of
magnitude d = (u-η)_+. Therefore every smaller sign remains independently
free and all fixed axes absorb this same offset. Use p=0 for a singleton. -/
theorem quietPrefix (p u e w : Int) (he : 0 ≤ e) (hw : 0 ≤ w) (hwe : w ≤ e)
    (hp : 0 ≤ p) (hpu : p ≤ u) (hu : u ≤ e+w) (hs : p+u ≤ 2*e) :
    let d := exc u e
    0 ≤ d ∧ d ≤ w ∧ d ≤ e ∧ p+d ≤ e ∧ 0 ≤ u-d ∧ u-d ≤ e := by
  dsimp [exc]; simp only [Int.max_def]; split <;> omega

/-- Affordability transfers from the original dimension n to any number of
removed axes between one and n−1. -/
theorem dropBudget (w e n r : Int) (hw : 0 ≤ w) (hr : r ≤ n-1)
    (hsmall : (n-1)*w ≤ e) : r*w ≤ e := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hr hw) hsmall

/-- If the first omitted coordinate u exceeds T, r omitted coordinates
already cost more than rT. -/
theorem expensiveDrop (r u e w S : Int) (hr : 0 < r) (hu : e+w < u)
    (hs : r*u ≤ S) : r*(e+w) < S := by
  have hh := Int.mul_lt_mul_of_pos_left hu hr
  omega

/-- Otherwise prefix maximality gives v+u>2η. The retained v is a real
expense in this shot, even though the bit is still available on later shots. -/
theorem pairingDrop (r v u e w S : Int) (hr : 1 ≤ r) (hvu : v ≤ u)
    (hpair : 2*e < v+u) (hs : v+r*u ≤ S) (hsmall : r*w ≤ e) :
    r*(e+w) < S := by
  have hh : 0 ≤ (r-1)*(u-e) := Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul] at hh
  rw [Int.mul_add]
  omega

/-- Telescope the *strict* price once bits start to disappear. -/
theorem spendingStep (spent cost k r T n : Int)
    (hprev : (n-k)*T ≤ spent) (hnew : r*T < cost) :
    (n-(k-r))*T < spent+cost := by
  rw [Int.sub_mul, Int.sub_mul] at *
  omega

/-- A step with no removed axes cannot undo an earlier strict budget. -/
theorem idleStep (spent cost k T n : Int) (hprev : (n-k)*T < spent)
    (hc : 0 ≤ cost) : (n-k)*T < spent+cost := by omega

/-- Local sharpness of insisting on full Cartesian subcubes: a report
shared by (+,-) and (-,+) on two equal-amplitude axes cannot exist
when a>η. Subtracting the two outputs cancels each world's common offset. -/
theorem noUniformSquare (a e y1 y2 b1 b2 : Int) (ha : e < a)
    (hp1 : -e ≤ y1-(a+b1)) (hm2 : y2-(-a+b1) ≤ e)
    (hm1 : y1-(-a+b2) ≤ e) (hp2 : -e ≤ y2-(a+b2)) : False := by omega

/-- An all-equal drive with small positive excess defeats the
strict per-shot full-subcube price outside its regime; this is not an
adaptive protocol, only a limitation of the proof strategy. -/
theorem witnessPrice (n e w d : Int) (hd : n*d < (n-1)*w-e) :
    n*(e+d) < (n-1)*(e+w) := by
  simp only [Int.sub_mul, Int.mul_add, Int.one_mul] at *
  omega

end SmallZero
#print axioms SmallZero.quietPrefix
#print axioms SmallZero.dropBudget
#print axioms SmallZero.expensiveDrop
#print axioms SmallZero.pairingDrop
#print axioms SmallZero.spendingStep
#print axioms SmallZero.idleStep
#print axioms SmallZero.noUniformSquare
#print axioms SmallZero.witnessPrice

