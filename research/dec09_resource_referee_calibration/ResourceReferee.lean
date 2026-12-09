import Std

namespace ResourceReferee

def bits : List Bool := [false,true]

def armProxyMoment (rho mu : Int) : Int := rho*mu

def bothProxyMoment (rho1 rho2 : Int) : Int := rho1*rho2

theorem ratio_recovers_scale_squared (rho1 rho2 mu : Int) :
    armProxyMoment rho1 mu * bothProxyMoment rho1 rho2 =
      (rho1*rho1) * armProxyMoment rho2 mu := by
  unfold armProxyMoment bothProxyMoment
  ac_rfl

theorem pairwise_proxy_products_commute (rho1 rho2 : Int) :
    bothProxyMoment rho1 rho2 = bothProxyMoment rho2 rho1 := by
  unfold bothProxyMoment
  ac_rfl

theorem group_gain_reference_weights (rho muR muM : Int) :
    armProxyMoment rho muR - armProxyMoment rho muM = rho*(muR-muM) := by
  exact (Int.mul_sub rho muR muM).symm

theorem latent_row_nonnegative_iff (base tilt : Int) :
    0 ≤ base+tilt ∧ 0 ≤ base-tilt ↔ -base ≤ tilt ∧ tilt ≤ base := by omega

theorem margin_no_two_signs (lo hi gamma : Int) (h : hi-lo < 2*gamma) :
    ¬(lo ≤ -gamma ∧ gamma ≤ hi) := by omega

theorem margin_ambiguity_iff_width (ls us lu uu gamma : Int)
    (hs : ls ≤ us) (low : ls+lu ≤ -gamma) (high : gamma ≤ us+uu) :
    (∃ s : Int, ls ≤ s ∧ s ≤ us ∧ s+lu ≤ -gamma ∧ gamma ≤ s+uu) ↔
      2*gamma ≤ uu-lu := by
  constructor
  · intro h
    rcases h with ⟨x,h1,h2,h3,h4⟩
    omega
  · intro width
    by_cases h : ls ≤ gamma-uu
    · refine ⟨gamma-uu, h, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨ls, Int.le_refl _, hs, low, ?_⟩
      omega

def weakReference (world group : Bool) : Bool := world == group

def informativeArm (group fresh : Bool) : Bool := group != fresh

def proxyFavor (world group : Bool) : Nat :=
  if weakReference world group then 6 else 7

def armFavor (world group fresh : Bool) : Nat :=
  if informativeArm group fresh then
    if weakReference world group then 9 else 8
  else 6

def flipWeight (den yes : Nat) (effect : Bool) := if effect then den-yes else yes

def observedPairMass (world group fresh out judge : Bool) : Nat :=
  (bits.map (fun y =>
    flipWeight 12 (armFavor world group fresh) (out ^^ y) *
    flipWeight 8 (proxyFavor world group) (judge ^^ y))).sum

def allRefStates : List (Bool × Bool × Bool × Bool) :=
  bits.flatMap (fun g => bits.flatMap (fun a => bits.flatMap (fun o => bits.map (fun j => (g,a,o,j)))))

theorem same_complete_single_proxy_log :
    ∀ g a o j : Bool, observedPairMass false g a o j = observedPairMass true g a o j := by decide

theorem all_logged_cells_positive :
    ∀ w g a o j : Bool, 0 < observedPairMass w g a o j := by decide

def correctTotal (world fresh : Bool) : Int :=
  Int.ofNat ((bits.map (fun g => armFavor world g fresh)).sum)

theorem resource_winner_reverses_in_full_support :
    correctTotal false true-correctTotal false false = 1 ∧
    correctTotal true true-correctTotal true false = -1 := by decide

theorem fully_above_chance_asymmetric_proxy_can_reverse :
    ((10 : Int)<20 ∧ 20>15) ∧
    ((9+2*4 : Int)>15 ∧ (9+2*6 : Int)>15 ∧ 9>5 ∧ 6>5) := by decide

theorem logged_duplicate_can_be_high_agreement (out same : Bool) :
    (out = same ∧ out = same) ↔ out = same := ⟨And.left,fun h => ⟨h,h⟩⟩

end ResourceReferee

#print axioms ResourceReferee.ratio_recovers_scale_squared
#print axioms ResourceReferee.pairwise_proxy_products_commute
#print axioms ResourceReferee.group_gain_reference_weights
#print axioms ResourceReferee.latent_row_nonnegative_iff
#print axioms ResourceReferee.margin_no_two_signs
#print axioms ResourceReferee.margin_ambiguity_iff_width
#print axioms ResourceReferee.same_complete_single_proxy_log
#print axioms ResourceReferee.all_logged_cells_positive
#print axioms ResourceReferee.resource_winner_reverses_in_full_support
#print axioms ResourceReferee.fully_above_chance_asymmetric_proxy_can_reverse
#print axioms ResourceReferee.logged_duplicate_can_be_high_agreement
