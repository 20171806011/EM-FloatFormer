import Chain

namespace Ordinal
set_option maxHeartbeats 3000000

def rate16 (informative aux : Bool) : Int :=
  if informative then (if aux then 7 else 1) else 4

def noiseMass (informative aux err : Bool) :=
  if err then rate16 informative aux else 16-rate16 informative aux

theorem fixed_marginal (i e : Bool) :
    noiseMass i false e + noiseMass i true e = (if e then 8 else 24) := by
  cases i <;> cases e <;> decide

theorem same_decisions (i u : Bool) : 0<rate16 i u ∧ rate16 i u<8 := by
  cases i <;> cases u <;> decide

/-- Four context cells share the same invariant output. The count is
    scaled by 16 per score coordinate; four cells average the cost. -/
def regimeLoss (q : Int) := (q-1)^2+(q-7)^2+2*(q-4)^2

theorem regime_loss_identity (q : Int) : regimeLoss q = 18+4*(q-4)^2 := by
  unfold regimeLoss
  grind

theorem regime_loss_optimum (q : Int) : 18≤regimeLoss q := by
  rw [regime_loss_identity]
  let d := q-4
  have h : 0 ≤ d^2 := by
    rw [Int.pow_succ,Int.pow_one]
    by_cases h : 0≤d
    · exact Int.mul_nonneg h h
    · have hp : 0≤-d := by omega
      have k := Int.mul_nonneg hp hp
      grind
  grind

theorem regime_loss_attained : regimeLoss 4 = 18 := by decide

theorem all_cost_thresholds (p q : Int)
    (h : ∀ t, (t<p) ↔ (t<q)) : p=q := by
  have hh := h p
  have hg := h q
  omega

theorem finite_cost_cell (p q lo hi : Int) (hp : lo < p ∧ p < hi)
    (hq : lo < q ∧ q < hi) (tests : List Int)
    (no_inside : ∀ t ∈ tests, t ≤ lo ∨ hi ≤ t) :
    ∀ t ∈ tests, (t<p) ↔ (t<q) := by
  intro t h
  rcases no_inside t h with c|c <;> omega

/-- Equal likelihood-ratio cross products give equal posterior odds
    with the same prior, algebraically before any divisions. -/
theorem same_weighted_fraction (p r a b c d : Int)
    (h : a*d=c*b) :
    (p*a)*(p*c+r*d) = (p*c)*(p*a+r*b) := by
  have g := congrArg (fun x => x*p*r) h
  grind

end Ordinal

