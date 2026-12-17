import Std
set_option autoImplicit false

namespace CoherentSourceIdentity

abbrev IQ := Int × Int

def add (z u : IQ) : IQ := (z.1 + u.1, z.2 + u.2)
def mul (z u : IQ) : IQ := (z.1*u.1-z.2*u.2, z.1*u.2+z.2*u.1)
def scale (s : Int) (z : IQ) : IQ := (s*z.1,s*z.2)
def normSq (z : IQ) : Int := z.1*z.1+z.2*z.2

inductive World where
  | persists | swaps | dropsB
  deriving DecidableEq

def a : World → IQ
  | .persists => (1,0) | .swaps => (0,1) | .dropsB => (1,1)

def b : World → IQ
  | .persists => (0,1) | .swaps => (1,0) | .dropsB => (0,0)

def total (w : World) : IQ := add (a w) (b w)

def view (phase : IQ) (w : World) : IQ := add (a w) (mul phase (b w))

theorem sameTotal (w : World) : total w = (1,1) := by
  cases w <;> decide

theorem noScalarClassifier : ¬ ∃ f : IQ → World, ∀ w, f (total w) = w := by
  intro h
  obtain ⟨f, hf⟩ := h
  have x := hf .persists
  have y := hf .swaps
  rw [sameTotal] at x y
  have bad : World.persists = World.swaps := x.symm.trans y
  cases bad

theorem halfTurnIQInjective (w v : World)
    (h : view (-1,0) w = view (-1,0) v) : w=v := by
  cases w <;> cases v <;> first | rfl | contradiction | (exfalso; exact (by decide) h)

theorem halfTurnSameMagnitude (w : World) :
    normSq (view (-1,0) w) = 2 := by
  cases w <;> decide

/-- One time-constant unit phase per world: identity, a minus sign, or -i. -/
def gain : World → IQ
  | .persists => (1,0) | .swaps => (-1,0) | .dropsB => (0,-1)

theorem constantGainMakesIdentical (w : World) :
    normSq (gain w) = 1 ∧ mul (gain w) (view (-1,0) w) = (1,-1) := by
  cases w <;> decide

theorem fullTransitionGaugeAlias (w : World) (n den : Int) :
    add (scale (den-n) (2,0)) (scale n (total w)) = (2*den-n,n) ∧
    mul (gain w) (scale n (view (-1,0) w)) = (n,-n) := by
  cases w <;> simp [gain, view, a, b, total, add, mul, scale] <;> omega

theorem quarterTurnDifferentPowers :
    normSq (view (0,1) .persists) = 0 ∧
    normSq (view (0,1) .swaps) = 4 ∧
    normSq (view (0,1) .dropsB) = 2 := by decide

theorem sourceTaggedIQInjective (w v : World) (h : a w = a v) : w = v := by
  cases w <;> cases v <;> first | rfl | contradiction | (exfalso; exact (by decide) h)

theorem noBinaryLabelInjective (tag : World → Bool) :
    ∃ w v : World, w ≠ v ∧ tag w = tag v := by
  cases ha : tag .persists <;> cases hb : tag .swaps <;> cases hd : tag .dropsB
  all_goals
    first
    | exact ⟨.persists,.swaps, by decide, ha.trans hb.symm⟩
    | exact ⟨.persists,.dropsB, by decide, ha.trans hd.symm⟩
    | exact ⟨.swaps,.dropsB, by decide, hb.trans hd.symm⟩

-- On a real/imag gauge fixed with known B phase ratio, unknown common
-- amplitude can still alias 2i and 1+i only after allowing dilation AND phase.
theorem freeGainQuarterTurnAlias :
    mul (1,0) (view (0,1) .swaps) = mul (1,1) (view (0,1) .dropsB) := by decide

#print axioms sameTotal
#print axioms noScalarClassifier
#print axioms halfTurnIQInjective
#print axioms halfTurnSameMagnitude
#print axioms constantGainMakesIdentical
#print axioms fullTransitionGaugeAlias
#print axioms quarterTurnDifferentPowers
#print axioms sourceTaggedIQInjective
#print axioms noBinaryLabelInjective
#print axioms freeGainQuarterTurnAlias
end CoherentSourceIdentity
