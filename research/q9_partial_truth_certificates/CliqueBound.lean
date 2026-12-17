import Mathlib.Tactic.Linarith

namespace Q9Clique

/-- In a separator's all-clear cell, h incoming bad rows can remove at most
h previously complete rows. Integrality and both endpoints are explicit. -/
theorem overlap_interval (sep clear bad erased : ℕ)
    (hc : clear≤sep) (hb : bad≤sep) (hec : erased≤clear) (heb : erased≤bad)
    (hf : bad-erased≤sep-clear) :
    clear-bad≤clear-erased ∧ clear-erased≤min clear (sep-bad) := by
  omega

/-- Exact finite attainability of every integer all-clear count in the
one-step overlap range; complements are filled inside the same separator. -/
theorem realize_count (sep clear bad k : ℕ)
    (hc : clear≤sep) (hb : bad≤sep)
    (hmin : clear-bad≤k) (hmax : k≤min clear (sep-bad)) :
    ∃ erased, erased≤clear ∧ erased≤bad ∧ bad-erased≤sep-clear ∧ clear-erased=k := by
  refine ⟨clear-k,?_,?_,?_,?_⟩ <;> omega

theorem greedy_clear (s a c : ℕ) (ha : a≤s) :
    c-(s-a) = c-min c (s-a) := by omega

theorem greedy_telescope (a b c : ℕ) : (a-b)-c = a-(b+c) := by omega

theorem reserve_cells (n a c : ℕ) (ha : a≤n) (hc : c≤a) :
    n-a = (n-c)-(a-c) := by omega

/-- If c matches the global bounds, reserving c complete rows leaves
enough separator opportunities to cover every remaining root-pass row. -/
theorem reserve_lower_bridge (root reserve fail : ℕ)
    (hlo : root-fail≤reserve) :
    (root-reserve)-fail=0 := by omega

/-- Old-fail strata contribute repairs, old-pass strata contribute
negative damage. No assumptions on the joint truth law of different rows. -/
theorem net_difference (repair retain oldpass : Int) :
    (repair + retain) - oldpass = repair - (oldpass-retain) := by omega

/-- Every exact integer signed difference inside the range is possible
whenever both stratified success-count intervals are filled. -/
theorem sum_interval (al au bl bu z : Int) (ha : al≤au) (hb : bl≤bu)
    (hl : al+bl≤z) (hu : z≤au+bu) :
    ∃ a b : Int, al≤a ∧ a≤au ∧ bl≤b ∧ b≤bu ∧ a+b=z := by
  refine ⟨max al (z-bu),z-max al (z-bu),?_,?_,?_,?_,?_⟩ <;> omega

end Q9Clique
#print axioms Q9Clique.overlap_interval
#print axioms Q9Clique.realize_count
#print axioms Q9Clique.greedy_clear
#print axioms Q9Clique.greedy_telescope
#print axioms Q9Clique.reserve_cells
#print axioms Q9Clique.reserve_lower_bridge
#print axioms Q9Clique.net_difference
#print axioms Q9Clique.sum_interval
