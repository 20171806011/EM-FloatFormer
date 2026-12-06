import Std
namespace Flux

/-- Cache a perturbation on the penultimate node only.
The last two potential increments cancel as a whole but not at the wall. -/
theorem localized_slopes (s : Int) : s + (-s) = 0 := by omega
theorem wall_flux_error (baseline perturbation : Int) :
    -(baseline-perturbation) - (-baseline) = perturbation := by omega

/-- Testing two adjacent residual components against the linear lift
recovers the last-edge error after grid scaling. -/
theorem two_node_reaction_correction (n a : Int) :
    (n-2)*a+(n-1)*(-2*a) = -(n*a) := by
  have h : n*(2*a)=2*(n*a) := by
    rw [←Int.mul_assoc, Int.mul_comm n 2, Int.mul_assoc]
  simp only [Int.sub_mul, Int.mul_neg, Int.neg_mul]
  omega

theorem endpoint_rearrangement (p : List Int) (start last : Int)
    (h : p.sum = last-start) :
    p.sum + start = last := by omega

theorem edge_energy_scaled (a : Int) :
    a*a+(-a)*(-a) = 2*(a*a) := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega

#print axioms localized_slopes
#print axioms wall_flux_error
#print axioms two_node_reaction_correction
#print axioms endpoint_rearrangement
#print axioms edge_energy_scaled
end Flux
