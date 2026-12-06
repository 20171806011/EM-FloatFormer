import Std
namespace Prefix

theorem interval_from_prefix (a b ma mb : Int) :
    (b-mb)-(a-ma) = b-a-(mb-ma) := by omega

theorem variable_step_telescope (prev next : Int) (incs : List Int)
    (h : incs.sum = next-prev) : prev+incs.sum = next := by omega

theorem endpoint_error (ea eb ε : Int) (a : -ε≤ea ∧ ea≤ε) (b : -ε≤eb ∧ eb≤ε) :
    -(2*ε)≤eb-ea ∧ eb-ea≤2*ε := by omega

theorem sixty_scale_pair :
    ((30:Int)+2 = 32) ∧ ((30:Int)-2 = 28) ∧ (32: Int)-28=4 := by decide

/-- If a common estimate is within e of each branch, separation is at most 2e. -/
theorem shared_estimate_separation (lo hi v e : Int)
    (hl : v-lo≤e) (hh : hi-v≤e) : hi-lo≤2*e := by omega

#print axioms interval_from_prefix
#print axioms variable_step_telescope
#print axioms endpoint_error
#print axioms sixty_scale_pair
#print axioms shared_estimate_separation
end Prefix
