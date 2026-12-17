import Std
namespace ThresholdBounds
/-- Any separator of any scores inside the rounding windows is in
their enclosing threshold interval. Integer-scaled bookkeeping;
the same inequalities over real scores are used in the written proof. -/
theorem necessity (negLo posHi negScore posScore t : Int)
    (hn : negLo ≤ negScore) (hp : posScore ≤ posHi)
    (h1 : negScore ≤ t) (h2 : t ≤ posScore) : negLo ≤ t ∧ t ≤ posHi := by omega

/-- If maximum active left endpoint is no greater than the original separator,
moving back to it preserves membership in this active interval. -/
theorem keep_overlap (lo hi left t : Int)
    (hl : lo ≤ left) (hlt : left ≤ t) (ht : t ≤ hi) :
    lo ≤ left ∧ left ≤ hi := by omega

#print axioms necessity
#print axioms keep_overlap
end ThresholdBounds
