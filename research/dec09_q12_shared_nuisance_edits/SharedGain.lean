import Std

namespace SharedGain

def frontEnd (s p₁ p₂ u : Int) := s+p₁+p₁+p₂+u

theorem weighted_same_power_edits :
    frontEnd 1 1 1 2 = 6 ∧ frontEnd 1 2 1 2 = 8 ∧
    frontEnd 1 1 2 2 = 7 ∧ frontEnd 1 2 1 0 = 6 := by decide

-- Here gain and score are in units of 1/168.
def shortcut (g : Int) : Int := max 0 (min 3 (24-g))
def direct (a : Int) : Int := 3*(a-1)

theorem false_matched_control_and_clamp :
    shortcut 28=direct 1 ∧ shortcut 21=direct 2 ∧
    shortcut 24=direct 1 ∧ shortcut 28≠direct 2 := by decide

theorem reserve_exact_clamp (s u₀ lo hi delta : Int)
    (hd : 0 ≤ delta) (hh : u₀ ≤ hi) :
    (∃ u : Int, lo≤u ∧ u≤hi ∧ s+u₀ = s+delta+u) ↔ delta≤u₀-lo := by
  constructor
  · rintro ⟨u,h,h₁,h₂⟩
    omega
  · intro h
    exact ⟨u₀-delta,by omega,by omega,by omega⟩

theorem inverse_gain_shortfall_numerator (s ell : Int) :
    (s+ell)-s=ell := by omega

theorem three_uncertainty_terms (rawA rawB trueA trueB hydA e gain : Int)
    (ha : -e ≤ rawA-trueA ∧ rawA-trueA≤e)
    (hb : -e ≤ rawB-hydA ∧ rawB-hydA≤e)
    (hg : -gain ≤ hydA-trueB ∧ hydA-trueB≤gain) :
    -(gain+e+e) ≤ (rawB-rawA)-(trueB-trueA) ∧
      (rawB-rawA)-(trueB-trueA) ≤ gain+e+e := by omega

def fold (t x : Int) := x - max 0 (x-t) - max 0 (x-t)

theorem fold_lipschitz (t x y : Int) (h : x≤y) :
    x-y ≤ fold t y-fold t x ∧ fold t y-fold t x ≤ y-x := by
  simp only [fold,Int.max_def]
  repeat first | split | omega

theorem alternative_null_same_readout (g base target n : Int)
    (hb : base = g+n+n) (ht : target = g-n-n) :
    base-n = g+n ∧ target+n = g-n := by omega

theorem fold_gap_at_baseline (g₀ gTop n d : Int) (h : d = max 0 (g₀-gTop)) :
    (fold gTop g₀-n-n)-(g₀+n+n)= -(d+d+n+n+n+n) := by
  simp only [fold]
  omega

theorem symmetric_minimax_two_worlds (g y : Int) :
    g ≤ max (y-g) (g-y) ∨ g ≤ max (y+g) (-g-y) := by
  simp only [Int.max_def]
  repeat first | split | omega

theorem strict_detection_margin (threshold effect radius estimate : Int)
    (ht : radius+radius<threshold) (he : threshold≤effect)
    (hb : -radius≤estimate-effect) : radius<estimate := by omega

theorem fixture_shortfall (s a : Int) (hs : s=6) (ha : a=1) :
    s*(s+a)=42 := by simp [hs,ha]

#print axioms weighted_same_power_edits
#print axioms false_matched_control_and_clamp
#print axioms reserve_exact_clamp
#print axioms inverse_gain_shortfall_numerator
#print axioms three_uncertainty_terms
#print axioms fold_lipschitz
#print axioms alternative_null_same_readout
#print axioms fold_gap_at_baseline
#print axioms symmetric_minimax_two_worlds
#print axioms strict_detection_margin
#print axioms fixture_shortfall

end SharedGain
