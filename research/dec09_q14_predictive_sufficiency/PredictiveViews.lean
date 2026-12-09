import Std

namespace PredictiveViews

def sign (s : Bool) : Int := if s then -1 else 1
def amp (g : Int) (s : Bool) : Int := g*sign s
def sq (x : Int) : Int := x*x

theorem opposite_modes_product (g : Int) (u t : Bool) :
    amp g u * amp g (u^^t) = (g*g)*sign t := by
  cases u <;> cases t <;> simp [amp,sign,Int.neg_mul,Int.mul_neg]

theorem phase_blind_quadrature (g : Int) (u t : Bool) :
    sq (amp g u)+sq (amp g (u^^t)) = 2*(g*g) := by
  cases u <;> cases t <;> simp [amp,sign,sq,Int.neg_mul,Int.mul_neg] <;> omega

theorem signed_mixed_power (g : Int) (u t ref : Bool) :
    sq (amp g u+amp g (u^^t^^ref)) = (2*(g*g))*(1+sign (t^^ref)) := by
  cases u <;> cases t <;> cases ref <;>
    simp [amp,sign,sq,Int.neg_mul,Int.mul_neg,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub] <;> omega

theorem exact_binary_power_codec_drops_residual (f : Bool → A → Bool) (h : Bool → Bool)
    (exactPower : ∀ g u, h (f g u) = g) (g : Bool) (u v : A) :
    f g u = f g v := by
  cases hu : f g u <;> cases hv : f g v
  · rfl
  · have p := exactPower g u
    have q := exactPower g v
    rw [hu] at p
    rw [hv] at q
    have opp := exactPower (!g) u
    cases hw : f (!g) u
    · rw [hw,p] at opp
      cases g <;> contradiction
    · rw [hw,q] at opp
      cases g <;> contradiction
  · have p := exactPower g u
    have q := exactPower g v
    rw [hu] at p
    rw [hv] at q
    have opp := exactPower (!g) u
    cases hw : f (!g) u
    · rw [hw,q] at opp
      cases g <;> contradiction
    · rw [hw,p] at opp
      cases g <;> contradiction
  · rfl

def pmarg (a b : Int) := a+b
def agree (pp mm : Int) := pp+mm

theorem matching_marginals_but_opposite_relation :
    (pmarg 1 0,pmarg 1 0) = (pmarg 0 1,pmarg 0 1) ∧
    agree 1 1 ≠ agree 0 0 := by decide

theorem full_two_mode_joint_recovered_from_coherent_view
    (pp pm mp mm pp' pm' mp' mm' : Int)
    (h1 : pp+pm=pp'+pm') (h2 : pp+mp=pp'+mp')
    (h3 : pp+mm=pp'+mm')
    (h4 : pp+pm+mp+mm=pp'+pm'+mp'+mm') :
    pp=pp' ∧ pm=pm' ∧ mp=mp' ∧ mm=mm' := by omega

theorem null_observable_checkerboard (pp pm mp mm k : Int) :
    (pp+k)+(pm-k)=pp+pm ∧ (pp+k)+(mp-k)=pp+mp ∧
    ((pp+k)+(mm+k))-((pm-k)+(mp-k)) = (pp+mm-pm-mp)+4*k := by omega

def observed (prev : Bool) (reference : Bool) : Bool := prev ^^ reference

theorem unresolved_fair_ref_reverses_labels (before : Bool) :
    ((observed before false).toNat+(observed before true).toNat) = 1 := by
  cases before <;> decide

theorem logged_ref_exactly_recovers_relative_phase (before reference : Bool) :
    observed before reference ^^ reference = before := by
  cases before <;> cases reference <;> decide

theorem binary_probability_vector_square (gamma d : Int) :
    sq (gamma*d)+sq (-(gamma*d)) = 2*((gamma*gamma)*(d*d)) := by
  unfold sq
  rw [Int.neg_mul_neg]
  have h : gamma*d*(gamma*d)=(gamma*gamma)*(d*d) := by ac_rfl
  rw [h]
  omega

end PredictiveViews

#print axioms PredictiveViews.opposite_modes_product
#print axioms PredictiveViews.phase_blind_quadrature
#print axioms PredictiveViews.signed_mixed_power
#print axioms PredictiveViews.exact_binary_power_codec_drops_residual
#print axioms PredictiveViews.matching_marginals_but_opposite_relation
#print axioms PredictiveViews.full_two_mode_joint_recovered_from_coherent_view
#print axioms PredictiveViews.null_observable_checkerboard
#print axioms PredictiveViews.unresolved_fair_ref_reverses_labels
#print axioms PredictiveViews.logged_ref_exactly_recovers_relative_phase
#print axioms PredictiveViews.binary_probability_vector_square
